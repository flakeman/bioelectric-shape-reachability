structure Tissue where
  shape : List Bool
  voltage : List Bool

def Compatible (s : Tissue) : Prop :=
  s.shape = s.voltage.map Bool.not

inductive Step : Tissue → Tissue → Prop where
  | grow (s : Tissue) (v : Bool) :
      Step s ⟨(!v) :: s.shape, v :: s.voltage⟩
  | retract (s : Tissue) (v : Bool) :
      Step ⟨(!v) :: s.shape, v :: s.voltage⟩ s
  | pulse (s : Tissue) (v : Bool) :
      Step ⟨(!v) :: s.shape, v :: s.voltage⟩
           ⟨v :: s.shape, (!v) :: s.voltage⟩

inductive Reachable : Tissue → Prop where
  | origin : Reachable ⟨[], []⟩
  | step {s t : Tissue} : Reachable s → Step s t → Reachable t

theorem step_preserves {s t : Tissue}
    (h : Step s t) (hs : Compatible s) : Compatible t := by
  cases h with
  | grow s v => simpa [Compatible] using hs
  | retract s v =>
      simp [Compatible] at hs ⊢
      exact hs
  | pulse s v =>
      simp [Compatible] at hs ⊢
      exact hs

theorem reachable_iff_compatible (s : Tissue) :
    Reachable s ↔ Compatible s := by
  constructor
  · intro h
    induction h with
    | origin => simp [Compatible]
    | step hr edge ih => exact step_preserves edge ih
  · intro h
    have encode (vs : List Bool) :
        Reachable ⟨vs.map Bool.not, vs⟩ := by
      induction vs with
      | nil => exact Reachable.origin
      | cons v vs ih =>
          simpa using
            (Reachable.step ih (Step.grow ⟨vs.map Bool.not, vs⟩ v))
    cases s with
    | mk shape voltage =>
        change shape = voltage.map Bool.not at h
        subst shape
        exact encode voltage