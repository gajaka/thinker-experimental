"""Shared admission contract for method results, independent of the study domain.

Operation already carries prerequisites, effect scope, cost, skill/handler and
possible outcomes. This module gives its effect contract one executable boundary.
Evidence truth remains the registered domain validator's separate responsibility.
"""


def check_effects(study, successor, operation, outcome):
    from .research import require, digest
    require(outcome in operation.outcomes,'Undeclared execution outcome')
    require((successor.identity,successor.criteria,successor.goal)==(study.identity,study.criteria,study.goal),'Changed research goal')
    before={f.id:f for f in study.facts};after={f.id:f for f in successor.facts}
    require(len(before)==len(study.facts) and len(after)==len(successor.facts),'Duplicate fact identity')
    require(set(before)<=set(after),'Forgot old fact identities')
    changes={}
    for ident,old in before.items():
        new=after[ident]
        require(digest(old.meaning)==digest(new.meaning) and type(old.control) is bool
                and type(new.control) is bool and old.control==new.control,'Changed fact meaning or evidence category')
        require(set(old.positive)<=set(new.positive) and set(old.negative)<=set(new.negative),'Discarded established history')
        if old!=new:
            require(ident in operation.resolves,'Undeclared scientific effect')
            changes[ident]=dict(before=old.status,after=new.status,positive=list(new.positive),negative=list(new.negative))
    newfacts=set(after)-set(before)
    require(not newfacts or operation.kind=='expand','Undeclared expansion')
    require(all(after[f].status=='open' for f in newfacts),'New questions cannot arrive preanswered in an expansion')
    if outcome in {'inconclusive','tool_failure'}:
        require(not changes and not newfacts,'Unresolved execution asserted a scientific judgment')
    return changes,newfacts
