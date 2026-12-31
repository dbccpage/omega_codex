import Gln.GaussianModel.Ramanujan.FormalSchemes.SectionCount.Vanishing
import Gln.GaussianModel.Ramanujan.FormalSchemes.SectionCount.MonomialFiltration
import Gln.GaussianModel.Ramanujan.FormalSchemes.SectionCount.Limits

namespace RamanujanBound.Formal.Count
open Filter Topology Space Finset ENNReal IsLocalRing
open Submodule (mem_iInf)
variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed k] {𝔛 : Space k p} {R : Type} [Ring R] [Algebra k R] (𝒱 : 𝔛.LocalSystem R)
  {N : ℕ} {n : ℤ} {s : Set (Fin 𝔛.c →₀ ℕ)} {α : Fin 𝔛.c →₀ ℕ} {F : Over 𝔛 R}

theorem isSheaf_rows (𝔞 n) : IsSheaf (rows 𝒱 𝔞 n) := fun _ _ => hom_eventually

theorem rows_sup (x) : rows 𝒱 (lay 𝔛 s) n x ⊔ (times R fun y => mon (𝔛.tAt y) α).range = rows 𝒱 (lay 𝔛 (insert α s)) n x := by
  refine le_antisymm (sup_le (fun F h => Reg.mono h (monomial_layer_mono (Set.subset_insert α s))) ?_) fun F h => ?_
  · rintro _ ⟨F, rfl⟩; exact rows_null (null_smul (fun _ => mon_mem (Set.mem_insert α s)) F)
  obtain ⟨G, m, z⟩ := hom_lift (lay 𝔛 s) (mem_rows.1 h)
  rw [lay_insert_eq_sup_span] at z
  obtain ⟨E, z⟩ := exists_sub_smul z
  exact Submodule.mem_sup.2 ⟨_, add_mem (mem_rows.2 m) (rows_null z), _, ⟨E, rfl⟩, by rw [DistribSMul.toLinearMap_apply]; abel⟩

theorem rows_comap (h : IsNext s α) (x) : (rows 𝒱 (lay 𝔛 s) n x).comap (times R fun y => mon (𝔛.tAt y) α) = rows 𝒱 𝔛.idealAt (n - dg 𝔛 α) x := by
  ext F
  rw [Submodule.mem_comap, DistribSMul.toLinearMap_apply]
  refine ⟨fun m => hom_div h.isCoherent (h.mem_sec x) (.of_forall h.of_mul) (mem_rows.1 m), fun m => ?_⟩
  obtain ⟨G, m, z⟩ := hom_lift (lay 𝔛 s) (mem_rows.1 m)
  rw [← sub_add_cancel F G, smul_add]
  exact add_mem (rows_null fun y => mem_nul_iff_slice_mem.2 fun i => by simpa using h.mul_mem (mem_nul_iff_slice_mem.1 (z y) i)) (rows_smul h.mem_sec (mem_rows.2 m))

noncomputable def formal (n : ℤ) : Submodule R (Over 𝔛 R) := ⨅ M, glob 𝒱 (fil 𝔛 M) n

def Deep (n : ℤ) (N : ℕ) : Prop := ∀ α, N ≤ wt α → Acyclic 𝒱 (n - dg 𝔛 α)

theorem eventually_deep (n : ℤ) : ∀ᶠ N in atTop, Deep 𝒱 n N :=
  let ⟨B, h⟩ := exists_acyclic 𝒱
  (eventually_ge_atTop ((𝔛.c + 1) * (n + B).toNat)).mono fun _ a α b => h _ (by have := (le_degree (a.trans b)).trans (degree_le_dg_le_sup_weight_mul α).1; omega)

theorem eventually_deep_zero : ∀ᶠ n in atBot, Deep 𝒱 n 0 :=
  let ⟨B, h⟩ := exists_acyclic 𝒱; (eventually_le_atBot (-B : ℤ)).mono fun _ _ _ _ => h _ (by omega)

variable {𝒱}

theorem mem_formal : F ∈ formal 𝒱 n ↔ 𝒱.IsRow n F := by
  rw [formal, isRow_iff]; simp only [Submodule.mem_iInf]
  exact ⟨fun h N x => Reg.mono (h _ x) (fil_le_pow le_rfl), fun h N x => Reg.mono (h N x) (pow_le_fil N)⟩

theorem fil_le_maximal {M : ℕ} (h : (𝔛.c + 1) * N ≤ M) (y) : fil 𝔛 M y ≤ maximalIdeal _ ^ N := (fil_le_pow h y).trans pow_le_maximal

theorem Deep.eq_zero (d : Deep 𝒱 n N) (h : F ∈ formal 𝒱 n) (z : F ∈ null R (fil 𝔛 N)) : F = 0 := by
  suffices ∀ M ≥ N, F ∈ null R (fil 𝔛 M) from funext fun y => MvPowerSeries.ext fun α =>
    mem_nul_pow_iff_coeff_eq_zero.1 (Submodule.smul_mono_left (fil_le_maximal (le_max_right N _) y) (this _ (le_max_left ..) y)) α α.degree.lt_succ_self
  refine fun M l => next_induction (P := fun s => F ∈ null R (lay 𝔛 s)) l z fun s α next l z => ?_
  rw [lay_insert_eq_sup_span] at z
  obtain ⟨E, z⟩ := exists_sub_smul z
  have : E ∈ null R 𝔛.idealAt := (d α l).zero <| (mem_iInf _).2 fun x => (rows_comap 𝒱 next x).le <|
    (Submodule.sub_mem_iff_right (rows 𝒱 (lay 𝔛 s) n x) (x := F) (Reg.mono ((mem_iInf _).1 ((mem_iInf _).1 h _) x) (monomial_layer_mono next.lt))).1 (rows_null z)
  exact (Submodule.sub_mem_iff_left (null R _) fun y => mem_nul_iff_slice_mem.2 fun i => by simpa using next.mul_mem (mem_nul_iff_slice_mem.1 (this y) i)).1 z

theorem Deep.exists_lift (d : Deep 𝒱 n N) (h : F ∈ glob 𝒱 (fil 𝔛 N) n) : ∃ G ∈ formal 𝒱 n, G - F ∈ null R (fil 𝔛 N) := by
  have (i F) (h : F ∈ glob 𝒱 (fil 𝔛 (N + i)) n) : ∃ G ∈ glob 𝒱 (fil 𝔛 (N + i + 1)) n, G - F ∈ null R (fil 𝔛 (N + i)) := by
    refine next_induction (P := fun s => ∃ G ∈ glob 𝒱 (lay 𝔛 s) n, G - F ∈ null R (fil 𝔛 (N + i))) (Nat.le_succ _) ⟨F, h, by simp⟩ ?_
    rintro s α next l ⟨G, m, z⟩
    obtain ⟨E, m⟩ := (isSheaf_rows 𝒱 (lay 𝔛 s) n).exists_lift (by simpa only [rows_comap 𝒱 next] using (d α (by omega)).one)
      fun x => (rows_sup (α := α) 𝒱 x).ge ((mem_iInf _).1 m x)
    exact ⟨_, (mem_iInf _).2 m, by rw [sub_right_comm]; exact sub_mem z (null_smul (fun _ => mon_mem l) E)⟩
  choose! step m z using this
  let u (i : ℕ) : Over 𝔛 R := i.rec F step
  have mu (i) : u i ∈ glob 𝒱 (fil 𝔛 (N + i)) n := i.rec h fun i => m i _
  choose G lim using fun y => Count.exists_limit (J := fun i => fil 𝔛 (N + i) y) (u := (u · y)) (fun _ _ l => fil_anti (by omega) y)
    (fun M => ⟨_, fil_le_maximal (Nat.le_add_left ..) y⟩) fun i => z i _ (mu i) y
  refine ⟨G, (mem_iInf _).2 fun i => (mem_iInf _).2 fun x => ?_, (lim · 0)⟩
  exact Reg.mono ((Submodule.sub_mem_iff_left (x := G) _ ((mem_iInf _).1 (mu i) x)).1 (rows_null (lim · i))) (fil_anti (Nat.le_add_left ..))

variable [RankRing R] (𝒱) (S : Finset 𝔛.Z)

theorem exists_h1_fil_le : ∃ a C : ℕ, ∀ N l M : ℕ, 0 < N → a * N ≤ l → h1 (rows 𝒱 (fil 𝔛 M) l) (null R (near S N)) ≤ C * l ^ (𝔛.d - 1) := by
  classical
  obtain ⟨⟨a, jet⟩, ⟨B, van⟩, C, bound⟩ := And.intro (exists_glob_jets 𝒱 S) (And.intro (exists_acyclic 𝒱) (exists_h1_le 𝒱))
  refine ⟨a + univ.sup 𝔛.weight + 1, (B + 1) ^ 𝔛.c * C, fun N l M pos le => ?_⟩
  have pl : 0 < l := le.trans_lt' (by positivity)
  let box := (Fintype.piFinset fun _ : Fin 𝔛.c => range ((B + 1) * l)).map Finsupp.equivFunOnFinite.symm.toEmbedding
  have := next_induction (P := fun s => h1 (rows 𝒱 (lay 𝔛 s) l) (null R (near S N)) ≤ #{α ∈ box | α ∉ s} * (C * l ^ (𝔛.r - 1))) M.zero_le
    ((h1_eq_zero fun x => eq_top_iff.2 fun F _ => rows_null fun y => mem_nul_iff_slice_mem.2 fun _ => fil_zero.ge trivial).trans_le bot_le) fun s α next _ ih => ?_
  · refine this.trans ((mul_le_mul_left (Nat.cast_le.2 (card_filter_le ..)) _).trans_eq ?_)
    rw [show 𝔛.d - 1 = 𝔛.c + (𝔛.r - 1) by have := 𝔛.two_le; have := 𝔛.d_eq; omega]
    simp [box, mul_pow]; ring
  refine ((isSheaf_rows 𝒱 _ _).h1_le (times R fun y => mon (𝔛.tAt y) α)).trans ?_
  simp only [rows_sup, rows_comap 𝒱 next]
  refine (add_le_add ih (h1_le_top ?_)).trans ?_
  · obtain d | d := le_total N α.degree
    · exact eq_top_iff.2 fun F _ => Submodule.mem_sup_left
        (null_smul (fun y => (mem_iInf _).2 fun _ => pow_le_maximal (Ideal.pow_le_pow_right d (mon_mem_pow α))) F)
    · have := (degree_le_dg_le_sup_weight_mul α).2.trans (Nat.mul_le_mul_left _ d)
      exact eq_top_mono (sup_le_sup_right (fun F m => smul_null m _) _) (jet N (l - dg 𝔛 α) pos (by zify at this le; linarith))
  by_cases b : α ∈ box
  · rw [show {β ∈ box | β ∉ s} = insert α {β ∈ box | β ∉ insert α s} by ext β; by_cases d : β = α <;> simp [d, b, next.notMem],
      card_insert_of_notMem (by simp), Nat.cast_succ, add_one_mul]
    exact add_le_add (by convert le_rfl) (bound l _ pl (by omega))
  · obtain ⟨j, b⟩ : ∃ j, (B + 1) * l ≤ α j := by simpa [box] using b
    have := b.trans ((α.le_degree j).trans (degree_le_dg_le_sup_weight_mul α).1)
    rw [h1, rel_eq_zero (van _ (by zify at this; nlinarith)).one, add_zero]
    gcongr; exact Set.subset_insert _ s

variable (R) in
noncomputable def jetsOver (N : ℕ) : Over 𝔛 R →ₗ[R] S → (Fin 𝔛.d → Fin N) → R :=
  .pi fun x => .pi fun α => MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ)) ∘ₗ .proj x.1

omit [Fact p.Prime] [CharP k p] [IsAlgClosed k] [Algebra k R] [RankRing R] in
theorem jetsOver_surjective [NeZero N] : Function.Surjective (jetsOver R S N) := fun c => by
  classical
  refine ⟨fun y α => if h : y ∈ S then c ⟨y, h⟩ fun i => .ofNat N (α i) else 0, funext₂ fun x α => ?_⟩
  change dite .. = _
  simp

omit [RankRing R] in
theorem jetsOver_eq_zero (m : F ∈ null R (near S ((𝔛.d + 1) * N))) (pos : 0 < N) : jetsOver R S N F = 0 := funext₂ fun x α => by
  have := m x
  rw [near, iInf_pos x.2] at this
  refine mem_nul_pow_iff_coeff_eq_zero.1 this (Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ)) ?_
  rw [Finsupp.degree_eq_sum]
  exact (sum_le_card_nsmul _ _ N fun i _ => (α i).2.le).trans_lt (by simpa [add_mul])

theorem exists_count : ∃ a C : ℕ, ∀ N l : ℕ, 0 < N → a * N ≤ l → rel ⊤ ((formal 𝒱 l).map (jetsOver R S N)) ≤ C * l ^ (𝔛.d - 1) := by
  obtain ⟨a, C, h⟩ := exists_h1_fil_le 𝒱 S
  refine ⟨a * (𝔛.d + 1), C, fun N l pos le => ?_⟩
  obtain ⟨M, deep, big⟩ := ((eventually_deep 𝒱 l).and (eventually_ge_atTop ((𝔛.c + 1) * ((𝔛.d + 1) * N)))).exists
  have := h ((𝔛.d + 1) * N) l M (by positivity) (by rwa [← mul_assoc])
  refine le_trans ?_ ((rel_le_h1 _ _).trans this)
  have _ := NeZero.of_pos pos
  rw [← (jetsOver R S N).range_eq_top.2 (jetsOver_surjective S), ← Submodule.map_top, rel_map]
  refine rel_anti fun F _ m => ?_
  obtain ⟨E, e, F, m, rfl⟩ := Submodule.mem_sup.1 m
  obtain ⟨G, g, z⟩ := deep.exists_lift ‹F ∈ _›
  exact ⟨G, g, by simpa [jetsOver_eq_zero S e pos, sub_eq_zero] using
    jetsOver_eq_zero S (null_mono (fun y => le_iInf fun _ => fil_le_maximal big y) z) pos⟩

end RamanujanBound.Formal.Count
