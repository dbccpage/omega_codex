import Gln.Reciprocity.FontaineMazur.Character.Trace.Basic

open Module

namespace FontaineMazurTheory.Character

namespace Linear

variable {k M V : Type} [Field k] [Group M] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {ρ : Representation k M V} {N : Subgroup M}

theorem IsSimple.exists_isCompl [hN : N.Normal] (h : IsSimple ρ) (red : ¬IsSimple (ρ.comp N.subtype)) :
    ∃ W U : Submodule k V, IsCompl W U ∧ W ≠ ⊥ ∧ U ≠ ⊥ ∧ ∀ n ∈ N, (∀ v ∈ W, ρ n v ∈ W) ∧ ∀ v ∈ U, ρ n v ∈ U := by
  let Stable (W : Submodule k V) := ∀ n ∈ N, ∀ v ∈ W, ρ n v ∈ W
  obtain ⟨W₀, stable, bot, top⟩ : ∃ W, Stable W ∧ W ≠ ⊥ ∧ W ≠ ⊤ := by simpa [IsSimple, Stable] using red
  obtain ⟨W, ⟨hW, ne⟩, least⟩ :=
    exists_minimalFor_of_wellFoundedLT (fun W => Stable W ∧ W ≠ ⊥) (finrank k ·) ⟨W₀, stable, bot⟩
  obtain ⟨U, le, ⟨hU, proper⟩, most⟩ := exists_maximal_ge_of_wellFoundedGT (fun U => Stable U ∧ U ≠ ⊤) W₀ ⟨stable, top⟩
  obtain ⟨v, mem, ne⟩ := W.ne_bot_iff.1 ne
  obtain ⟨g, hg⟩ := not_forall.1 (mt (h.eq_top ne) proper)
  have out : ¬W.map (ρ g) ≤ U := fun le => hg (le ⟨v, mem, rfl⟩)
  have hW' : Stable (W.map (ρ g)) := by
    rintro n hn _ ⟨w, hw, rfl⟩
    exact ⟨_, hW _ (hN.conj_mem' n hn g) w hw, by simp⟩
  refine ⟨W.map (ρ g), U, .of_eq ?_ ?_, fun e => out (e.le.trans bot_le), ne_bot_of_le_ne_bot bot le,
    fun n hn => ⟨hW' n hn, hU n hn⟩⟩ <;> by_contra ne
  · have lt := (Submodule.finrank_lt_finrank_of_lt (inf_lt_left.2 out)).trans_le (W.finrank_map_le (ρ g))
    exact lt.not_ge (least ⟨fun n hn v hv => ⟨hW' n hn v hv.1, hU n hn v hv.2⟩, ne⟩ lt.le)
  · refine out (le_sup_left.trans (most ⟨fun n hn v hv => ?_, ne⟩ le_sup_right))
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    exact map_add (ρ n) a b ▸ Submodule.add_mem_sup (hW' n hn a ha) (hU n hn b hb)

theorem IsSimple.exists_commute [CharZero k] [Nontrivial V] [N.Normal] (h : IsSimple ρ)
    (red : ¬IsSimple (ρ.comp N.subtype)) :
    ∃ A : End k V, A ≠ 0 ∧ LinearMap.trace k V A = 0 ∧ ∀ n ∈ N, ∀ v, A (ρ n v) = ρ n (A v) := by
  obtain ⟨W, U, compl, hW, hU, stable⟩ := h.exists_isCompl red
  obtain ⟨P, left, right⟩ : ∃ P : End k V, (∀ v ∈ W, P v = v) ∧ ∀ v ∈ U, P v = 0 :=
    ⟨W.projection U compl, by simp, by simp⟩
  obtain ⟨c, hc⟩ : ∃ c : k, c * finrank k V = LinearMap.trace k V P :=
    ⟨_, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne')⟩
  refine ⟨P - c • 1, fun e => ?_, by simp [hc], fun n hn v => ?_⟩
  · obtain ⟨w, hw, w0⟩ := W.ne_bot_iff.1 hW
    obtain ⟨u, hu, u0⟩ := U.ne_bot_iff.1 hU
    obtain rfl : c = 0 := by simpa [right u hu, u0] using LinearMap.congr_fun e u
    simpa [left w hw, w0] using LinearMap.congr_fun e w
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (compl.sup_eq_top.ge (Submodule.mem_top (x := v)))
    simp [left a ha, right b hb, left _ ((stable n hn).1 a ha), right _ ((stable n hn).2 b hb)]

theorem exists_eigenvector [IsAlgClosed k] {D : Submodule k V} (ne : D ≠ ⊥) (stable : ∀ g, ∀ v ∈ D, ρ g v ∈ D)
    (comm : ∀ a b, ∀ v ∈ D, ρ a (ρ b v) = ρ b (ρ a v)) : ∃ v ∈ D, v ≠ 0 ∧ ∃ c : M →* k, ∀ g, ρ g v = c g • v := by
  obtain ⟨W, le, ⟨ne, stable⟩, least⟩ :=
    exists_minimal_le_of_wellFoundedLT (fun W : Submodule k V => W ≠ ⊥ ∧ ∀ g, ∀ v ∈ W, ρ g v ∈ W) D ⟨ne, stable⟩
  have := Submodule.nontrivial_iff_ne_bot.2 ne
  obtain ⟨v, mem, ne⟩ := W.ne_bot_iff.1 ne
  have (g : M) : ∃ c : k, ρ g v = c • v := by
    obtain ⟨c, hc⟩ := End.exists_eigenvalue ((ρ g).restrict (stable g))
    obtain ⟨u, hu⟩ := hc.exists_hasEigenvector
    refine ⟨c, End.mem_eigenspace_iff.1 (least (y := W ⊓ End.eigenspace (ρ g) c) ⟨?_, fun a w hw => ?_⟩ inf_le_left mem).2⟩
    · exact (Submodule.ne_bot_iff _).2
        ⟨u, ⟨u.2, End.mem_eigenspace_iff.2 (congrArg Subtype.val hu.apply_eq_smul)⟩, by simpa using hu.2⟩
    · refine ⟨stable a w hw.1, End.mem_eigenspace_iff.2 ?_⟩
      rw [comm g a w (le hw.1), End.mem_eigenspace_iff.1 hw.2, map_smul]
  choose c hc using this
  refine ⟨v, le mem, ne, ⟨⟨c, smul_left_injective k ne (by simp [← hc])⟩, fun a b => smul_left_injective k ne ?_⟩, hc⟩
  change c (a * b) • v = (c a * c b) • v
  rw [← hc, map_mul, End.mul_apply, hc, map_smul, hc, smul_smul, mul_comm]

variable (ρ) in
structure IsInducedFrom (T : Subgroup M) (W : Submodule k V) : Prop where
  ne_bot : W ≠ ⊥
  stable : ∀ g ∈ T, ∀ w ∈ W, ρ g w ∈ W
  exists_proj : ∃ p : V →ₗ[k] W, (∀ w : W, p w = w) ∧ ∀ g ∉ T, ∀ w ∈ W, p (ρ g w) = 0

theorem IsSimple.exists_isInducedFrom [CharZero k] [IsAlgClosed k] [Nontrivial V] (h : IsSimple ρ)
    (comm : ∀ a b, a * b * a⁻¹ * b⁻¹ ∈ N) (red : ¬IsSimple (ρ.comp N.subtype)) :
    ∃ T W, N ≤ T ∧ T ≠ ⊤ ∧ IsInducedFrom ρ T W := by
  have hN : N.Normal := ⟨fun n hn g => by simpa using mul_mem (comm g n) hn⟩
  obtain ⟨A, ne, trace, commute⟩ := h.exists_commute red
  let σ := ρ.linHom ρ
  have hσ (g A v) : σ g A v = ρ g (A (ρ g⁻¹ v)) := rfl
  have mul (a b A) : σ a (σ b A) = σ (a * b) A := by rw [map_mul]; rfl
  obtain ⟨D, mem⟩ : ∃ D : Submodule k (V →ₗ[k] V), ∀ A, A ∈ D ↔ LinearMap.trace k V A = 0 ∧ ∀ n ∈ N, σ n A = A :=
    ⟨LinearMap.ker (LinearMap.trace k V) ⊓ ⨅ n ∈ N, LinearMap.eqLocus (σ n) .id, by simp⟩
  have congr {A} (hA : A ∈ D) {a b} (hn : b⁻¹ * a ∈ N) : σ a A = σ b A := by
    rw [← mul_inv_cancel_left b a, ← mul, ((mem A).1 hA).2 _ hn]
  obtain ⟨A, hA, ne, c, hc⟩ := exists_eigenvector (ρ := σ) (D := D)
    (D.ne_bot_iff.2 ⟨A, (mem A).2 ⟨trace, fun n hn => by ext v; simp [hσ, commute _ (inv_mem hn)]⟩, ne⟩)
    (fun g A hA => (mem _).2 ⟨(LinearMap.trace_comp_comm' (A ∘ₗ ρ g⁻¹) (ρ g)).trans
      ((congrArg _ (by ext; simp)).trans ((mem A).1 hA).1),
      fun n hn => (mul ..).trans (congr hA (mul_assoc g⁻¹ n g ▸ hN.conj_mem' n hn g))⟩)
    (fun a b A hA => by rw [mul, mul]; exact congr hA (by simpa [mul_assoc] using comm a⁻¹ b⁻¹))
  obtain ⟨μ, hμ⟩ := End.exists_eigenvalue A
  have moves (g) {v} (hv : v ∈ End.eigenspace A μ) : ρ g v ∈ End.eigenspace A (c g⁻¹ * μ) := by
    rw [End.mem_eigenspace_iff] at hv ⊢
    simpa [hσ, hv, mul_smul] using congrArg (ρ g) (LinearMap.congr_fun (hc g⁻¹) v)
  have moved : ¬∀ g, c g * μ = μ := fun fixed => by
    have top := (h (End.eigenspace A μ) fun g v hv => fixed g⁻¹ ▸ moves g hv).resolve_left hμ
    obtain rfl : A = μ • 1 := LinearMap.ext fun v => End.mem_eigenspace_iff.1 (top.ge Submodule.mem_top)
    obtain rfl : μ = 0 := by simpa [finrank_pos.ne'] using ((mem _).1 hA).1
    simp at ne
  have ker (g) : c g⁻¹ * μ = μ ↔ g ∈ c.ker := by
    rw [← inv_mem_iff, MonoidHom.mem_ker, mul_eq_right₀ fun e => moved (by simp [e])]
  obtain ⟨U, le, compl⟩ := (End.eigenspaces_iSupIndep A μ).symm.exists_isCompl
  refine ⟨c.ker, End.eigenspace A μ, fun n hn => smul_left_injective k ne ?_, fun e => moved fun g => ?_, hμ,
    fun g hg w hw => (ker g).2 hg ▸ moves g hw, Submodule.projectionOnto _ U compl.symm, fun w => by simp,
    fun g hg w hw => ?_⟩
  · simpa [← hc] using ((mem A).1 hA).2 n hn
  · simpa using (ker g⁻¹).2 (e ▸ trivial)
  · simpa using iSup₂_le_iff.1 le _ (mt (ker g).1 hg) (moves g hw)

theorem IsInducedFrom.exists_isSummand {S T : Subgroup M} {ρ : Representation k S V} {W : Submodule k V}
    (h : IsInducedFrom ρ (T.subgroupOf S) W) (simple : IsSimple ρ) {ι : Type} [Fintype ι] {x : ι → M}
    (hx : IsTransversal T S x) :
    ∃ τ', IsSummand T τ' (res T (traceOf ρ)) ∧ ∀ g, traceOf ρ g = ∑ i, τ' ((x i)⁻¹ * g * x i) := by
  obtain ⟨ne, stable, p, proj, kills⟩ := h
  let σ : Representation k T V := ρ.comp (Subgroup.inclusion hx.le)
  have hW (g) : W ≤ W.comap (σ g) := stable (Subgroup.inclusion hx.le g) g.2
  refine ⟨traceOf (σ.subrepresentation W hW), ⟨isTrace_traceOf _, ?_⟩, fun g => ?_⟩
  · rw [eq_traceOf (τ := res T (traceOf ρ)) σ (fun _ => res_of_notMem) fun g => (res_of_mem g.2).trans (dif_pos (hx.le g.2)),
      traceOf_eq_add σ W hW, add_sub_cancel_left]
    exact isTrace_traceOf _
  by_cases hg : g ∈ S; swap
  · rw [sum_conj_eq_zero (isTrace_traceOf _) hx hg]; exact dif_neg hg
  lift g to S using hg
  let y (i) : S := ⟨x i, hx.mem i⟩
  have value (g : S) : traceOf (σ.subrepresentation W hW) g.1 = LinearMap.trace k W (p ∘ₗ ρ g ∘ₗ W.subtype) := by
    unfold traceOf; split_ifs with hg
    · exact congrArg _ (LinearMap.ext fun w => (proj _).symm)
    · exact (map_zero _).symm.trans (congrArg _ (LinearMap.ext fun w => (kills g hg w w.2).symm))
  obtain ⟨w, hw, ne⟩ := W.ne_bot_iff.1 ne
  have one : ∑ i, ρ (y i) ∘ₗ W.subtype ∘ₗ p ∘ₗ ρ (y i)⁻¹ = 1 := LinearMap.eqLocus_eq_top.1 (simple.eq_top ne fun g => by
    obtain ⟨j, hj, only⟩ := hx.existsUnique g g.2
    rw [LinearMap.mem_eqLocus, LinearMap.sum_apply, Fintype.sum_eq_single j fun i ne => by
      simpa using congrArg (fun w : W => ρ (y i) w) (kills ((y i)⁻¹ * g) (mt (only i) ne) w hw)]
    simpa using congrArg (fun w : W => ρ (y j) w) (proj ⟨_, stable ((y j)⁻¹ * g) hj w hw⟩))
  refine (dif_pos g.2).trans ?_
  rw [Representation.character, ← mul_one (ρ g), ← one, Finset.mul_sum, map_sum]
  refine Fintype.sum_congr _ _ fun i => .trans ?_ (value ((y i)⁻¹ * g * y i)).symm
  rw [map_mul ρ, map_mul ρ]
  exact LinearMap.trace_comp_comm' (p ∘ₗ ρ (y i)⁻¹) (ρ g ∘ₗ ρ (y i) ∘ₗ W.subtype)

end Linear

open Linear

variable {k G Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [Group Q] [Finite Q] {τ : G → k}

theorem IsIrreducibleTrace.restrict_or_induced {π : G →* Q} (onto : Function.Surjective π) {S : Subgroup Q}
    (h : IsIrreducibleTrace (S.comap π) τ) :
    IsIrreducibleTrace (⁅S, S⁆.comap π) (res (⁅S, S⁆.comap π) τ) ∨
      ∃ T < S, ∃ τ', IsSummand (T.comap π) τ' (res (T.comap π) τ) ∧ ∃ (n : ℕ) (x : Fin n → G),
        IsTransversal (T.comap π) (S.comap π) x ∧ ∀ g, τ g = ∑ i, τ' ((x i)⁻¹ * g * x i) := by
  obtain ⟨r, ρ, simple, eq⟩ := exists_isSimple h
  have le : ⁅S, S⁆.comap π ≤ S.comap π := Subgroup.comap_mono S.commutator_le_self
  by_cases red : IsSimple (ρ.comp ((⁅S, S⁆.comap π).subgroupOf (S.comap π)).subtype)
  · exact .inl (isIrreducibleTrace (ρ.comp (Subgroup.inclusion le)) (fun W hW => red W fun g => hW ⟨g.1.1, g.2⟩)
      (fun _ => res_of_notMem) fun g => (res_of_mem g.2).trans (eq ⟨g, le g.2⟩))
  obtain ⟨T₀, W, above, proper, induced⟩ := simple.exists_isInducedFrom (fun a b => by
    have : π a * π b * (π a)⁻¹ * (π b)⁻¹ ∈ ⁅S, S⁆ := Subgroup.commutator_mem_commutator (H₁ := S) (H₂ := S) a.2 b.2
    simpa [Subgroup.mem_subgroupOf] using this) red
  obtain ⟨T, hT⟩ : ∃ T : Subgroup Q, T.comap π = T₀.map (S.comap π).subtype :=
    ⟨_, Subgroup.comap_map_eq_self ((Subgroup.ker_le_comap π ⁅S, S⁆).trans fun g hg => ⟨⟨g, le hg⟩, above hg, rfl⟩)⟩
  have below : T.comap π ≤ S.comap π := hT ▸ Subgroup.map_subtype_le T₀
  obtain rfl : (T.comap π).subgroupOf (S.comap π) = T₀ :=
    hT ▸ Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _) T₀
  have : (T.comap π).FiniteIndex := Subgroup.finiteIndex_of_le (Subgroup.ker_le_comap π T)
  obtain ⟨n, x, hx⟩ := exists_isTransversal below
  obtain ⟨τ', summand, sum⟩ := induced.exists_isSummand simple hx
  obtain rfl := eq_traceOf ρ h.zero eq
  exact .inr ⟨T, ((Subgroup.comap_le_comap_of_surjective onto).1 below).lt_of_ne fun e => proper (by simp [e]),
    τ', summand, n, x, hx, sum⟩

end FontaineMazurTheory.Character
