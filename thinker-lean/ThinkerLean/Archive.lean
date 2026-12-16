import ThinkerLean.Lifecycle

namespace Thinker

universe u
variable {A : Type u}

/-- The node archive only; this does not formalize the full research graph. -/
def Archive (A : Type u) := Nat → Option (ResearchState A)

def insertQuestion (archive : Archive A) (s : ResearchState A) : Archive A :=
  fun id => if id = s.artifact.id then some s else archive id

theorem insert_lookup (archive : Archive A) (s : ResearchState A) :
    insertQuestion archive s s.artifact.id = some s := by
  simp [insertQuestion]

theorem fresh_insert_preserves_existing {archive : Archive A} {s old : ResearchState A}
    {id : Nat} (fresh : archive s.artifact.id = none) (existing : archive id = some old) :
    insertQuestion archive s id = some old := by
  have different : id ≠ s.artifact.id := by
    intro heq
    rw [heq, fresh] at existing
    contradiction
  simp [insertQuestion, different, existing]

def ArchiveSound (archive : Archive A) : Prop :=
  ∀ id s, archive id = some s → Sound s

theorem insert_preserves_archive_sound {archive : Archive A} {s : ResearchState A}
    (oldSound : ArchiveSound archive) (newSound : Sound s) :
    ArchiveSound (insertQuestion archive s) := by
  intro id found h
  by_cases same : id = s.artifact.id
  · have heq : s = found := Option.some.inj (by simpa [insertQuestion, same] using h)
    subst found
    exact newSound
  · exact oldSound id found (by simpa [insertQuestion, same] using h)

end Thinker
