import Gln.GaussianModel.SteinbergForms.Descent.Transport.NarrowComplexes.TowerSum
import Gln.GaussianModel.SteinbergForms.Descent.Transport.NarrowComplexes.TwistedCone
import Gln.GaussianModel.SteinbergForms.Descent.Transport.Mixing.FrameValues

noncomputable section

namespace SteinbergForms.Descent.Transport
open GaussianFoundations Lin.Sub Cx SteinbergRankThree.Picard.Slices Triangles Finset Real
open GaussianFoundations.Laurent (Op)

section
variable {Ω : Lin} [Tensor Ω] {J : Type} [Preorder J] {P P₁ : J → Class Ω} {σ : Angles (QuasiIsoClass P)} {A A' E : Cx Ω J} {B Q Q' X : Ω.Sub Unit} {S Z : Set Site} {M ψ : ℝ}

variable (σ Z M) in
structure StabilityHypotheses : Prop where
  pos : 0 ≤ M
  mem (j) : (On Zᶜ : Class Ω) ≤ P j
  cuts {Y : Set Site} : Y.Countable → CutsIn (fun j => P j ⊓ On Yᶜ) σ
  cut {E : Cx Ω J} {X : Ω.Sub Unit} : E.In P → On Zᶜ X → (∀ n j, Indep (E.sub n j) X) → Scaled σ (cl P (E.cut X)) (rk X) σ (cl P E)
  mass_le {E : Cx Ω J} {c} : E.In P → (∀ j, E.size j ≤ c) → σ.mass (cl P E) ≤ M * c

theorem StabilityHypotheses.exists_splitter [Complete Ω] [Maass.IsRich Ω] (apt : StabilityHypotheses σ Z M) {Y} (l : Z ⊆ Y) (cZ : Y.Countable) (o : On S B) (s : S.Countable) (d : Disjoint S Y) :
    ∃ S' ⊇ S, ∃ C, S'.Countable ∧ Disjoint S' Y ∧ Splitter (fun j => P j ⊓ On S'ᶜ) B C σ := by
  have b := On.mono o d.subset_compl_right
  obtain ⟨C, -, c, k⟩ := Maass.rich_top.exists_isCompl_off Maass.auxiliaryOperator_top cZ b
  have ⟨T, sub, cT, fix⟩ := c
  replace b := On.mono b (Set.compl_subset_compl.2 l)
  replace c := On.mono c (Set.compl_subset_compl.2 l)
  have i {ι : Type} [Finite ι] {U : Ω.Sub ι} (u : On (S ∪ T)ᶜ U) : Indep U B ∧ Indep U C :=
    ⟨(On.indep_compl (On.inl o) u).symm, (On.indep_compl ⟨T, Set.subset_union_right, cT, fix⟩ u).symm⟩
  exact ⟨S ∪ T, Set.subset_union_left, C, s.union cT, by sites, fun _ => inf_le_left, k.disjoint, (apt.mem · b), (apt.mem · c),
    fun u => (eq_split k (i u.2).1 (i u.2).2).ge, fun e => apt.cut (fun n j => (e n j).1) b fun n j => (i (e n j).2).1,
    fun e => apt.cut (fun n j => (e n j).1) c fun n j => (i (e n j).2).2⟩

variable {δ : Op Ω} {f : A.Hom E}

theorem isIn_twist (a : A.In P) (x : ∀ j, P j X) (d : ∀ j, P j δ.graph) : (twist δ f X).In P := fun n j =>
  (P j).inf ((P j).comap (isIn_cut a x n j)) (graphOf_mem δ (d j) _)

theorem isIn_twists {T : ℕ →o _} (a : A.In P) (x : ∀ i j, P j (T i)) (d : ∀ j, P j δ.graph) : (twists δ f T).In (steps P) :=
  fun n p => isIn_twist (f := f) a (x p.2) d n p.1

theorem isIn_spanning {T : ℕ →o _} (t : ∀ j, Takes δ f (T j) Q) (a : A.In P) (e : E.In P) (x : ∀ i j, P j (T i)) (q : ∀ j, P j Q) (d : ∀ j, P j δ.graph) :
    (spanning t).cone.In (steps P) := (isIn_twists a x d).cone (fun n p => isIn_cut e q n p.1) _

theorem isQuasi_first {T : ℕ →o _} (t : ∀ j, Takes δ f (T j) Q) (z : T 0 = ⊥) : (t 0).hom.inr.IsQuasi := Cx.Hom.isQuasi_inr _ fun n j => by
  rw [(isQuasi_untwist δ f (T 0)).h_eq, z, h_cut fun _ => .bot_right, rk_bot, zero_mul]

namespace StabilityHypotheses
variable (apt : StabilityHypotheses σ Z M) (d : On Zᶜ δ.graph) (a : A.In P) (e : E.In P) (oQ : On Zᶜ Q)
include apt d a

theorem above_twist (o : On Zᶜ X) (i : ∀ n j, Indep (A.sub n j) X) : σ.above ψ (cl P (twist δ f X)) ≤ σ.above ψ (cl P A) := by
  rw [(isQuasi_untwist δ f X).cl_eq (isIn_twist a (apt.mem · o) (apt.mem · d)) (isIn_cut a (apt.mem · o)), (apt.cut a o i).above]
  exact mul_le_of_le_one_left (σ.above_nonneg ..) (rk_le_one X)

include e oQ

theorem above_pieces {T : ℕ →o _} (t : ∀ j, Takes δ f (T j) Q) (o : ∀ i, On Zᶜ (T i)) (i : ∀ i n j, Indep (A.sub n j) (T i)) (q) :
    (total σ (q + 1)).above (ψ - π) (cl _ (gr (spanning t).cone)) ≤ 3 * ((q + 1) * σ.above ψ (cl P A)) := by
  have x : (twists δ f T).In (steps P) := isIn_twists a (fun i j => apt.mem j (o i)) (apt.mem · d)
  have y : ((E.cut Q).comap Prod.fst monotone_fst).In (steps P) := fun n p => isIn_cut e (apt.mem · oQ) n p.1
  have x₁ := isIn_prev x; have y₁ := isIn_prev y
  have l : (total σ (q + 1)).above ψ (cl _ (twists δ f T)) ≤ (q + 1) * σ.above ψ (cl P A) := by
    simp only [total_above, (scaled_atStep σ x _).above, one_mul]
    exact (sum_le_sum fun j _ => apt.above_twist (f := f) d a (o j) (i j)).trans (by simp)
  have z : (total σ (q + 1)).above (ψ - π) (cl _ (gr ((E.cut Q).comap Prod.fst monotone_fst))) ≤ 0 := by
    grw [cl_cone_eq_zero (f := up _) (.of_iso 1 (by simp) (by simp) fun h => by rwa [Mat.one_app]), Angles.above_le_mass, Angles.mass_zero, mul_zero]
  have k : cl (steps P) (grHom (spanning t)).cone = cl _ (gr (spanning t).cone) := by
    rw [(Cx.Hom.isQuasi_transpose (up _) (up _) (prevHom (spanning t)) (spanning t) (by simp)).cl_eq (by cx_in) (by cx_in)]
    exact cl_cone_right (g := .id (spanning t).cone) .id _ (up _) (fun _ => by ext (i | i) <;> simp) (isIn_prev (x.cone y (spanning t)))
  rw [← k]
  exact (above_cone (ψ - π) (tri (grHom (spanning t))) (above_cone ψ (tri (up (twists δ f T))) (above_prev_le σ x q ψ) l) z).trans (by linarith)

theorem above_last {T} {g : A'.Hom A} (a' : A'.In P) (t : Takes δ f X Q) (t' : Takes δ (f.comp g) T Q) (l : X ≤ T) (o : On Zᶜ X) (o' : On Zᶜ T)
    (i : A.In fun _ => Apart X) (i' : A'.In fun _ => Apart X ⊓ Apart T) :
    σ.above (ψ - 2) (cl P t'.hom.cone) ≤ 2 * (rk X * σ.mass (cl P g.cone) + σ.mass (cl P t.hom.cone) + σ.above ψ (cl P A')) := by
  have x₁ := isIn_twist (f := f) a (apt.mem · o) (apt.mem · d)
  have x₂ := isIn_twist (f := f.comp g) a' (apt.mem · o) (apt.mem · d)
  have x₃ := isIn_twist (f := f.comp g) a' (apt.mem · o') (apt.mem · d)
  have y := isIn_cut e (apt.mem · oQ); have y₁ := isIn_cut a (apt.mem · o); have y₂ := isIn_cut a' (apt.mem · o)
  let u : (twist δ (f.comp g) X).Hom (twist δ (f.comp g) T) := ⟨1, by simp, fun h => by
    rw [Mat.one_app]; exact ⟨⟨h.1.1, mem_pow.2 fun i => l (mem_pow.1 h.1.2 i)⟩, h.2⟩⟩
  let v : (twist δ (f.comp g) X).Hom (twist δ f X) := ⟨.pair (g.mat.comp .fst) .snd, by simp [g.comm], fun h =>
    Lin.Sub.mem_inf.2 ⟨by simpa using (g.cut X).mem (Lin.Sub.mem_comap.1 h.1), by simp [(mem_graphOf δ).1 h.2]⟩⟩
  have k : cl P v.cone = cl P (g.cone.cut X) := by
    rw [← cone_cut, cl_cone_right (isQuasi_untwist δ f X) v _ (factors_comp _ _), cl_cone_left (isQuasi_untwist δ (f.comp g) X) (g.cut X) _ fun _ => by simp [v]]
  have m := σ.mass_le (tri_comp v t.hom (t'.hom.comp u) fun _ => by simp [u, v])
  rw [k, (apt.cut (a'.cone a g) o (Cx.In.cone (P := fun _ => Apart X) (fun n j => (i' n j).1) i g)).mass] at m
  have b := above_cone ψ (tri u) (apt.above_twist (ψ := ψ) d a' o fun n j => (i' n j).1) (apt.above_twist (ψ := ψ) d a' o' fun n j => (i' n j).2)
  exact (above_cone (ψ - 2) (tri_comp u t'.hom _ (factors_comp _ _)) b (σ.above_le_mass (ψ - 2) _)).trans (by linarith)

end StabilityHypotheses

namespace Stage
variable {Y : Set Site} (s : Stage B S Y)

def diff : Op Ω := s.rem true - s.rem false
def target : Ω.Sub Unit := s.value ⊓ s.cell ⊔ s.diff.graph.relImage (s.Γ s.q)

theorem on_diff : On Yᶜ s.diff.graph := by
  obtain ⟨A, p, c, a⟩ := s.on_rem true
  obtain ⟨A', q, d, b⟩ := s.on_rem false
  refine ⟨A ∪ A', Set.union_subset p q, c.union d, fun g h => ?_⟩
  simp only [← Op.graph_smul, Op.graph_inj] at a b ⊢
  rw [diff, smul_sub, a g fun _ m => h _ (.inl m), b g fun _ m => h _ (.inr m)]

theorem diff_mem (v : Unit → Ω.M) : (fun i => s.diff (v i)) ∈ s.cell := 
  have h (b) : (fun i => s.rem b (v i)) ∈ s.cell := s.range_le b (by simp)
  sub_mem (h true) (h false)
theorem Γ_le_T (j) : s.Γ j ≤ s.T j := le_sup_right.trans ((s.Γ_sup j).trans_le (sup_le (s.T_mono (j.sub_le 1)) inf_le_left))

theorem Γ_le (j) : s.Γ j ≤ s.Γ s.q := by
  induction j with
  | zero => exact s.Γ_mono s.q.zero_le
  | succ j h => exact (lt_or_ge j s.q).elim (s.Γ_mono ·) fun l =>
    (le_inf le_rfl ((s.Γ_le_T _).trans ((s.T_le _).trans (s.T_mono l)))).trans ((s.Γ_inf (j + 1)).trans_le h)

theorem target_le : s.target ≤ s.cell := sup_le inf_le_right fun v h => by
  obtain ⟨w, -, e⟩ := mem_relImage.1 h
  convert s.diff_mem w; exact (Op.rel_graph.1 e).symm

theorem rk_ker_le : rk (s.source ⊓ s.diff.ker) ≤ rk s.source - (1 - s.err) * rk s.cell := by
  have := s.onto
  rw [← excess_bot₂ (relImage ..), excess_relImage₂, excess_eq_rank_sub_rank_inf₂, show RamanujanBound.Pigeon.pre (s.rem true - s.rem false) ⊥ = s.diff.ker by ext; simp [diff, funext_iff]] at this; linarith

variable {D : Finset ℤ} {c : ℝ} (support : ∀ n ∉ D, ∀ j, E.sub n j = ⊥)
include support

theorem exists_target (l : Nat.card E.ι * s.err ≤ c) :
    ∃ k : ((E.cut s.value).cut s.cell).Hom (E.cut s.target), k.mat = 1 ∧ ∀ j, k.cone.size j ≤ #D * (c * rk s.cell) := by
  have le (n j) : ((E.cut s.value).cut s.cell).sub n j ≤ (E.cut s.target).sub n j := fun _ h =>
    ⟨h.1.1, mem_pow.2 fun i => le_sup_left (a := s.value ⊓ s.cell) ⟨mem_pow.1 h.1.2 i, mem_pow.1 h.2 i⟩⟩
  refine ⟨⟨1, by simp, fun h => by rw [Mat.one_app]; exact le _ _ h⟩, rfl, fun j =>
    size_cone_le _ (by simp +contextual [support]) (by simp +contextual [support]) fun n _ => ?_⟩
  have a : exc s.target s.value ≤ s.err * rk s.cell := by grw [target, excess_sup_le₂, excess_eq_zero₂.2 inf_le_left, zero_add]; exact s.exc_le
  have b : exc ((E.cut s.target).sub n j) (((E.cut s.value).cut s.cell).sub n j) ≤ Nat.card E.ι * exc s.target s.value := by
    grw [excess_inf_le₂, excess_inf_inf, excess_self₃, excess_pow, excess_eq_zero₂.2 (show (E.cut s.target).sub n j ≤ s.cell.pow E.ι from fun _ h => mem_pow.2 fun i => s.target_le (mem_pow.1 h.2 i))]; simp
  have := s.pos
  rw [excess_of_ge₂ (le n j)] at b
  rw [Lin.Sub.map_one]; linear_combination b + (Nat.card E.ι : ℝ) * a + rk s.cell * l

theorem size_source (t : Takes s.diff f s.source s.cell) (inj : ∀ x : _ → Ω.M, f.mat.app x = 0 → x = 0) (a : A.In fun _ => On s.sitesᶜ)
    (e : E.In fun _ => On s.sitesᶜ) (l : Nat.card E.ι * s.err ≤ c) (j) (gap : ∀ n ∈ D, rk (E.sub n j) - rk (A.sub n j) ≤ c) :
    t.hom.cone.size j ≤ #D * (4 * (c * rk s.cell)) := by
  have le (n) : rk (A.sub n j) ≤ rk (E.sub n j) := (rk_map_eq fun x _ => inj x).ge.trans (rk_mono (map_le_iff.2 fun _ => f.mem))
  have r (n) := (rk_twist_le t inj n j).1.trans (rk_inf_pow (On.indep_compl s.on_source (a n j)).symm)
  refine size_cone_le _ (fun n h => rk_eq_zero.1 ?_) (by simp +contextual [support]) fun n h => ?_
  · rw [r, le_antisymm ((le n).trans (by simp [support n h])) (rk_nonneg _), zero_mul]
  have := s.pos; have := sub_nonneg.2 s.rk_source
  rw [rk_inf_pow (On.indep_compl s.on_cell (e n j)).symm]
  linear_combination 2 * (rk_twist_le t inj n j).2 - r n + rk s.cell * (gap n h + 3 * l) + (rk s.cell - rk s.source) * (le n).trans (rk_le_card _) +
    (Nat.card E.ι : ℝ) * (3 * s.rk_ker_le + 2 * s.rk_source + rk_nonneg (s.source ⊓ s.diff.ker))

end Stage

variable (σ B S Z M ψ) in
structure Ready {Y} (s : Stage B S Y) (f : A.Hom E) (u ε : ℝ) : Prop where
  subset : Z ∪ S ⊆ Y
  source : A.In fun j => P j ⊓ On (s.sites ∪ S)ᶜ
  target : E.In fun j => P j ⊓ On (s.sites ∪ S)ᶜ
  inj (x : _ → Ω.M) : f.mat.app x = 0 → x = 0
  takes {n j x} : x ∈ A.sub n j → (fun i => s.diff (f.mat.app x i)) ∈ E.sub n j
  near : ∃ (D : Finset ℤ) (c : ℝ), (∀ n ∉ D, ∀ j, E.sub n j = ⊥) ∧ Nat.card E.ι * s.err ≤ c ∧ (∀ j, ∀ n ∈ D, rk (E.sub n j) - rk (A.sub n j) ≤ c) ∧ M * #D * c ≤ ε
  clean : ∀ η > 0, ∃ (A' : Cx Ω J) (g : A'.Hom A), (A'.In fun j => P j ⊓ On (s.sites ∪ S)ᶜ) ∧ σ.above ψ (cl P A') ≤ η ∧ σ.mass (cl P g.cone) ≤ ε
  mass : σ.mass (cl P E) ≤ u
  narrow : wide σ ψ (cl P E) ≤ ε
  narrow_cut : wide σ ψ (cl P (E.cut s.value)) ≤ ε
  lin_cut (t) : σ.lin t (cl P (E.cut s.value)) ≤ rk B * σ.lin t (cl P E) + ε

end

theorem exists_of_ready {ε : ℝ} (pos : 0 < ε) : ∃ δ > 0, ∀ {Ω : Lin} [Tensor Ω] {J : Type} [Preorder J] {P : J → Class Ω} {σ : Angles (QuasiIsoClass P)}
    {A E : Cx Ω J} {B C S Y Z M ψ u} {s : Stage B S Y} {f : A.Hom E}, StabilityHypotheses σ Z M → Splitter (fun j => P j ⊓ On Sᶜ) B C σ → On S B → S.Countable → Disjoint S Z →
      0 < u → Ready σ B S Z M ψ s f u (δ * u) → ∃ V, Degenerates (fun j => P j ⊓ On Sᶜ) σ B ψ (ε * (rk s.cell * u)) ((ofCut E s.value).cut s.cell) V := by
  obtain ⟨δ', d0, main⟩ := exists_degenerates (half_pos pos)
  obtain ⟨δ, δ0, l₁, l₂⟩ : ∃ δ > 0, δ ≤ δ' / 12 ∧ δ ≤ ε / 2 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  refine ⟨δ, δ0, fun {Ω _ J _ P σ A E B C S Y Z M ψ u s f} apt sp oB cS dS u0 r => ?_⟩
  have m0 := s.pos; have dY := s.disjoint; have sub := r.subset
  have e0 : 0 < δ * (rk s.cell * u) := by positivity
  replace l₁ := mul_le_mul_of_nonneg_right l₁ (mul_pos m0 u0).le
  replace l₂ := mul_le_mul_of_nonneg_right l₂ (mul_pos m0 u0).le
  obtain ⟨s₁, s₂, s₃, s₄, s₅, s₆⟩ : s.sites ⊆ Zᶜ ∧ s.sites ⊆ Sᶜ ∧ Yᶜ ⊆ Zᶜ ∧ Yᶜ ⊆ Sᶜ ∧ s.sites ∪ S ⊆ Zᶜ ∧ S ∪ (s.sites ∪ Y)ᶜ ⊆ Zᶜ := by
    clear * - dY sub dS; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> sites
  obtain ⟨D, c, support, err, gap, small⟩ := r.near
  obtain ⟨A', g, a', top, mass⟩ := r.clean (δ * (rk s.cell * u) / (s.q + 1)) (by positivity)
  have one {X : Cx Ω J} (x : X.In fun j => P j ⊓ On (s.sites ∪ S)ᶜ) : X.In P := x.mono fun _ => inf_le_left
  have two {X : Cx Ω J} (x : X.In fun j => P j ⊓ On (s.sites ∪ S)ᶜ) : X.In fun j => P j ⊓ On Sᶜ := fun n j => (x n j).imp_right (On.mono · (by simp))
  have ind {X : Cx Ω J} (x : X.In fun j => P j ⊓ On (s.sites ∪ S)ᶜ) {T : Ω.Sub Unit} (o : On (s.sites ∪ S) T) (n j) := (On.indep_compl o (x n j).2).symm
  have own {T : Ω.Sub Unit} (o : On s.sites T) (j) : (P j ⊓ On Sᶜ) T := ⟨apt.mem j (On.mono o s₁), On.mono o s₂⟩
  have oδ := On.mono s.on_diff s₃; have oQ := On.mono s.on_cell s₁
  have oB' : On Zᶜ s.target := (On _).sup ((On _).inf (On.mono s.on_value s₆) oQ) ((On _).relImage oδ (On.mono (s.on_Γ _) s₅))
  have mem {n j x} (h : x ∈ A'.sub n j) : (fun i => s.diff ((f.comp g).mat.app x i)) ∈ E.sub n j := by simpa using r.takes (g.mem h)
  have t (j) : Takes s.diff (f.comp g) ((⟨s.T, s.T_mono⟩ : ℕ →o _) j) s.cell := ⟨mem, fun _ => s.diff_mem _⟩
  have t' (j) : Takes s.diff (f.comp g) ((⟨s.Γ, s.Γ_mono⟩ : ℕ →o _) j) s.target :=
    ⟨mem, fun h => le_sup_right (a := s.value ⊓ s.cell) (mem_relImage.2 ⟨_, s.Γ_le j h, by simp⟩)⟩
  obtain ⟨k, ek, quasi⟩ := exists_leading (B := B) t t' s.target_le s.Γ_inf (fun n i j => by
    have o := ind a' (On.inl (s.on_T (j - 1))) n i
    exact (inf_pow_sup o (ind a' (s.on_Γ j) n i)).symm.trans (s.Γ_sup j ▸ inf_pow_sup o (ind a' ((On _).inf (On.inl (s.on_T j)) (On.inr oB)) n i)))
    fun _ => Op.apply_mem (On.indep_compl oB (On.mono s.on_diff s₄))
  obtain ⟨i, ei, size⟩ := s.exists_target support err
  have x := isIn_spanning t (two a') (two r.target) (fun i => own (s.on_T i)) (own s.on_cell) fun j => ⟨apt.mem j oδ, On.mono s.on_diff s₄⟩
  have x' := isIn_spanning t' (one a') (one r.target) (fun i j => apt.mem j (On.mono (s.on_Γ i) s₅)) (apt.mem · oB') (apt.mem · oδ)
  have y := isIn_cut (two r.target) (own s.on_cell); have y' := isIn_cut (one r.target) (apt.mem · oB')
  have y₁ := isIn_cut (one r.target) (apt.mem · (On.mono s.on_value s₆)); have y₂ := isIn_cut y₁ (apt.mem · oQ)
  have q := isQuasi_first t s.T_zero; have q' := isQuasi_first t' (le_bot_iff.1 ((s.Γ_le_T 0).trans s.T_zero.le))
  have z : (t 0).hom.cone.In fun j => P j ⊓ On Sᶜ := fun n j => x n (j, 0)
  have z' : (t' 0).hom.cone.In P := fun n j => x' n (j, 0)
  have c₀ : cl P (E.cut s.cell) = cl P (face (spanning t).cone 0) := q.cl_eq (y.mono sp.le) (z.mono sp.le)
  have c₁ : Scaled _ _ 1 σ (cl P (E.cut s.cell)) := c₀ ▸ scaled_atStep σ (sp.isIn x) 0
  have c₂ : Scaled (atStep σ 0) (cl _ (spanning t').cone) 1 σ (cl P (E.cut s.target)) := q'.cl_eq y' z' ▸ scaled_atStep σ x' 0
  have c₃ := apt.cut (one r.target) oQ (ind r.target (On.inl s.on_cell))
  have c₄ := apt.cut y₁ oQ fun n j => (ind r.target (On.inl s.on_cell) n j).inf_left
    (On.indep ((On _).pow s.on_value) s.on_cell (by clear * - s₂; sites))
  have mi : σ.mass (cl P i.cone) ≤ δ * (rk s.cell * u) := (apt.mass_le (y₂.cone y' i) size).trans (by linear_combination rk s.cell * small)
  have top' := (le_div_iff₀' (by positivity)).1 top
  obtain ⟨V, v⟩ := main (q := s.q) (ψ := ψ) k sp (apt.cuts cS) (fun E e θ η p =>
      let ⟨A, f, a, h⟩ := apt.cuts Set.countable_empty E (fun n j => ⟨e n j, by simp⟩) θ η p; ⟨A, f, a.mono fun _ => inf_le_left, h⟩)
    (mul_pos m0 u0) (by grw [c₁.mass, c₃.mass, r.mass, one_mul])
    ⟨x, by grw [c₁.above, c₃.above, above_le_wide, r.narrow]; linarith only [l₁, e0], by grw [c₁.below, c₃.below, below_le_wide, r.narrow]; linarith only [l₁, e0],
      (apt.above_pieces oδ (one a') (one r.target) oQ t (fun i => On.mono (s.on_T i) s₁) (fun i => ind a' (On.inl (s.on_T i))) _).trans (by linarith only [top', l₁, e0]), by
      have t₀ : Takes s.diff f s.source s.cell := ⟨r.takes, fun _ => s.diff_mem _⟩
      have b := apt.mass_le ((isIn_twist (one r.source) (apt.mem · (On.mono s.on_source s₁)) (apt.mem · oδ)).cone (y.mono sp.le) t₀.hom) fun j =>
        s.size_source support t₀ r.inj (fun n j => On.mono (r.source n j).2 (by simp)) (fun n j => On.mono (r.target n j).2 (by simp)) err j (gap j)
      rw [(scaled_atStep σ (sp.isIn x) _).above, one_mul]
      refine (apt.above_last oδ (one r.source) (one r.target) oQ (one a') t₀ (t s.q) s.source_le (On.mono s.on_source s₁) (On.mono (s.on_T _) s₁)
        (ind r.source (On.inl s.on_source)) fun n j => ⟨ind a' (On.inl s.on_source) n j, ind a' (On.inl (s.on_T _)) n j⟩).trans ?_
      linear_combination 12 * l₁ + 2 * (mul_le_mul s.rk_source mass (σ.mass_nonneg _) m0.le + b + top.trans (div_le_self e0.le (by simp))) + 8 * rk s.cell * small⟩
    x' quasi (by grw [c₂.wide, wide_le σ (tri i), c₄.wide, r.narrow_cut, wide, σ.above_le_mass, σ.below_le_mass, mi]; linarith only [l₁, e0]) fun θ => by
      grw [c₂.lin, c₁.lin, σ.lin_add (tri i), c₄.lin, c₃.lin, r.lin_cut, le_abs_self (σ.lin θ (cl P i.cone)), abs_lin_le, mi]; linarith only [l₁, e0]
  refine ⟨V, v.isIn, by linarith only [v.wide_le, l₂, e0], fun θ => by rw [c₀]; linarith only [v.lin_le θ, l₂, e0], fun {ρ D} p n => ?_⟩
  have : _ ≤ D * σ.mass (cl P ((t' 0).hom.inr.comp i).cone) := p.near sp n ((ofCut E s.value).cut s.cell) (faceHom (full k) 0) ((t' 0).hom.inr.comp i) q
    (fun _ => by simp [ek, ei]) (y₂.cone z' _) y z
  rw [← cl_cone_right q' i _ (factors_comp _ _)] at this
  have D0 := p.pos
  linear_combination le_of_abs_le this + v.probe p n + D * (mi + l₂)

end SteinbergForms.Descent.Transport
