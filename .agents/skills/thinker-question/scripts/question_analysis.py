#!/usr/bin/env python3
"""Exact information analysis of questions in an explicitly finite model.

An answer map labels each possible world. This analyzes what learning an
answer could distinguish; it does not discover the actual world or validate
the translation from natural language. No probabilities or ranking scores.
"""
import argparse
import hashlib
import itertools
import json
from pathlib import Path


def validate(model):
    worlds = model["worlds"]
    if not worlds or any(not isinstance(w, str) or not w for w in worlds):
        raise ValueError("World IDs must be nonempty strings")
    if len(set(worlds)) != len(worlds):
        raise ValueError("Duplicate world IDs")
    for ident, observation in model["questions"].items():
        if not ident or not observation.get("meaning"):
            raise ValueError("Each question needs an ID and a meaning")
        answers = observation["answers"]
        if set(answers) != set(worlds):
            raise ValueError("Each answer map must cover exactly the declared worlds")
        if any(not isinstance(a, str) or not a for a in answers.values()):
            raise ValueError("Answers must be nonempty string labels")
    for name, domain in model["contexts"].items():
        if not name or len(domain) != len(set(domain)) or not set(domain) <= set(worlds):
            raise ValueError("Invalid context domain")
    return model


def domain(model, context):
    if context not in model["contexts"]:
        raise ValueError("Unknown context")
    worlds = model["contexts"][context]
    if not worlds:
        raise ValueError("Empty context: resolve inconsistent assumptions before assessing questions")
    return worlds


def signature(model, world, ids):
    return tuple(model["questions"][ident]["answers"][world] for ident in ids)


def identifiers(model, ids):
    if len(ids) != len(set(ids)) or not set(ids) <= set(model["questions"]):
        raise ValueError("Question references must be distinct, known IDs")


def obstruction(model, worlds, source, target):
    """Return equal source answers with unequal target answers, or None."""
    for x, y in itertools.combinations(worlds, 2):
        if signature(model, x, source) == signature(model, y, source):
            if signature(model, x, target) != signature(model, y, target):
                return {"worlds": [x, y], "source_answer": list(signature(model, x, source)),
                        "target_answers": [list(signature(model, w, target)) for w in [x, y]]}
    return None


def compare(model, context, left, right):
    worlds = domain(model, context)
    identifiers(model, left)
    identifiers(model, right)
    lr = obstruction(model, worlds, left, right)
    rl = obstruction(model, worlds, right, left)
    if lr is None and rl is None:
        relation = "same_information"
    elif lr is None:
        relation = "left_strictly_refines_right"
    elif rl is None:
        relation = "right_strictly_refines_left"
    else:
        relation = "incomparable"
    return {"context": context, "left": left, "right": right, "relation": relation,
            "left_to_right_obstruction": lr, "right_to_left_obstruction": rl}


def assess(model, context, known, questions, goal):
    worlds = domain(model, context)
    identifiers(model, known)
    identifiers(model, questions)
    identifiers(model, [goal])
    if not questions:
        raise ValueError("Select at least one question")
    combined = list(dict.fromkeys(known + questions))
    novelty = obstruction(model, worlds, known, questions)
    before, after = {}, {}
    for w in worlds:
        k, q = signature(model, w, known), signature(model, w, questions)
        value = signature(model, w, [goal])[0]
        before.setdefault(k, set()).add(value)
        after.setdefault((k, q), set()).add(value)
    branches = []
    for (k, q), values in sorted(after.items()):
        branches.append({"known_answer": list(k), "question_answer": list(q),
                         "goal_before": sorted(before[k]), "goal_after": sorted(values),
                         "eliminated_goal_answers": sorted(before[k] - values)})
    already = obstruction(model, worlds, known, [goal]) is None
    complete = obstruction(model, worlds, combined, [goal]) is None
    progress = any(b["eliminated_goal_answers"] for b in branches)
    effect = ("already_settled" if already else "settles_goal" if complete
              else "narrows_some_answers" if progress else "no_immediate_goal_narrowing")
    return {"context": context, "known": known, "questions": questions, "goal": goal,
            "informationally_new": novelty is not None, "novelty_witness": novelty,
            "goal_already_determined": already, "goal_determined_after": complete,
            "possible_goal_progress": progress, "goal_effect": effect, "branches": branches,
            "scope": "Exact for the supplied finite answer maps; no answer has been observed.",
            "policy_boundary": "No immediate progress does not justify retirement: combinations may help."}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model", type=Path)
    parser.add_argument("--context", default="all")
    parser.add_argument("--known", nargs="*", default=[])
    parser.add_argument("--questions", nargs="+", required=True)
    parser.add_argument("--goal", required=True)
    parser.add_argument("--compare-to", nargs="+")
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    try:
        model = validate(json.loads(args.model.read_text()))
        result = assess(model, args.context, args.known, args.questions, args.goal)
        if args.compare_to:
            result["comparison"] = compare(model, args.context, args.questions, args.compare_to)
        result["model_sha256"] = hashlib.sha256(args.model.read_bytes()).hexdigest()
        result["analyzer_sha256"] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    except (KeyError, ValueError, TypeError) as error:
        parser.error(str(error))
    output = json.dumps(result, indent=2) + "\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(output)
    else:
        print(output, end="")


if __name__ == "__main__":
    main()
