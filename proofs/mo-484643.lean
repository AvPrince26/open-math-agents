import OMAStatements.S_mo_484643

theorem OMA.solution : type_of% @OMA.S_mo_484643.main := by
  intro S
  have hord : OMA.S_mo_484643.IsOrdinal S.lamM := S.woodinM_spec.1
  have hcore := S.coreK_spec (S.seg S.M S.lamM)
  have hmem : S.lamM ∈ S.seg S.M S.lamM := hcore.2.1 (hcore.1.2.1 S.lamM hord)
  have hself : S.lamM ∈ S.lamM := (S.seg_spec S.M S.lamM hord).2.2.1 S.lamM hord |>.mp hmem
  exact False.elim (S.ordinal_irrefl S.lamM hord hself)
