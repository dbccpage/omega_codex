import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.DegreeScaling
import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.NearlyFreeLattice
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Monoid

noncomputable section
namespace SteinbergForms.Crossing.Diagonal
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Finset Filter Topology Lifting Degrees Nets
open Lin.Map (image_le_iff)

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ α β : Type} [Finite α] [Finite β] {U : Set Site} {m : K.Sub Unit} {θ : ℝ}
set_option linter.unusedSectionVars false

theorem image_pow_le {κ κ' : Type} [Finite κ] [Finite κ'] {f : K.Map κ κ'} {X : K.Sub Unit} (i : Indep f.graph X) : f.image (X.pow κ) ≤ X.pow κ' := Lin.Map.image_le_iff.2 fun x m => by
  obtain ⟨z, ⟨g, p⟩, rfl⟩ := (map_inf_pow (f := .fst) i).ge ⟨⟨Sum.elim x (f x), Lin.Map.mem_graph.2 rfl, by simp⟩, m⟩
  have := fun j => Lin.Sub.mem_pow.1 p (.inr j)
  have g := Lin.Map.mem_graph.1 g
  simp_all [Function.comp_def, Lin.Sub.mem_pow]

theorem eventually_twist {η} {X Y : K.Mod Unit} (c : core X ≤ core Y) (h : exc (span X) (span Y) < η) : ∀ᶠ t in atTop, Near (0, η) (twist t X) Y := by
  obtain ⟨a, m, fix, k⟩ := exists_proj_act X (core X)
  have le : (1 - a).act X ≤ X := by grw [act_sub_le, k]; simp
  obtain ⟨f, -, e⟩ := exists_act_lat (M := (1 - a).act X) (by rw [core_act]; exact bot_unique (image_le_iff.2 fun x h => by simp [fix x h])) rfl
  have s : X ≤ (1 - a).act X ⊔ sub (core X) := by
    conv_lhs => rw [← act_one X, ← sub_add_cancel 1 a]
    grw [act_add_le, k, inf_le_right]
  filter_upwards [eventually_near (e := (0, η - exc (span X) (span Y))) (M := lat (span ((1 - a).act X)) ⊓ f.submodulePreimage (sub (span Y))) (Y := f.submodulePreimage Y)
    (inf_le_of_left_le (lat_le_ball _)).within (by simp) le_rfl (sub_pos.2 h)] with t n
  replace n := (n.act f).right (act_le_iff.2 le_rfl)
  rw [act_twist, act_inf_preact, e] at n
  refine ((((((Near.near_of_excess_le₂ (e := (0, exc (span X) (span Y))) le_rfl (le_refl (exc (span X) (span Y)))).inf _).left (le_inf le_rfl (le.trans (span_le_iff.1 le_rfl)))).twist t).trans n).absorb
    (le_core_iff.1 c)).left (by simpa using twist_le_twist (le_refl t) s) |>.weaken

theorem act_lat_smul {f : K.Map α β} {X : K.Mod α} (o : On Uᶜ m) (h : On U f.graph) (x : Lies U X) : f.act (lat m • X) = lat m • f.act X := by
  rw [act_eq_relImage, act_eq_relImage, smul_relImage, left_eq_inf, ← act_eq_relImage, span_lat, ← sub.map_pow, ← span_le_iff, span_act, span_smul, span_lat]
  grw [inf_le_right]; exact image_pow_le (On.indep_compl h o)

theorem on_blockMap {α β : Type} [Fintype α] [Fintype β] {σ : α → Type} {τ : β → Type} [∀ i, Finite (σ i)] [∀ j, Finite (τ j)] {f : ∀ i j, K.Map (σ i) (τ j)}
    (h : ∀ i j, (On U).HasMap (f i j)) : (On U).HasMap (blockMap f) := .sum fun _ _ => .sum fun _ _ => .comp (.comp (.ofMat _) (h _ _)) (.ofMat _)

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {n W : ℕ} [NeZero n] {A : Nets κ n} {S : ι → A.Parts}

section
variable {σ : (κ → ℕ) → Type} [∀ a, Finite (σ a)] {R : Rep K A.degrees σ} (o : On Uᶜ m) (h : ∀ {a b s}, s ∈ A.hom a b → On U (R.act a b s).graph)
include o h

theorem stable_smul {X : ∀ a, K.Mod (σ a)} (l : ∀ a, Lies U (X a)) (s : (R.map sub).Stable X) : (R.map sub).Stable fun a => lat m • X a :=
  Rep.stable_iff.2 ⟨fun a b _ k => (act_lat_smul o (h k) (l a)).trans_le (by have := l b; have := Lies.act (l a) (h k); exact smul_le_right (s.image_le k)),
    fun a => le_trans (by have := l a; exact smul_le_self (lat_le_ball m)) ((Rep.stable_iff.1 s).2 a)⟩

theorem ranks_smul {P Q : (R.map sub).Pair} (l : ∀ a, Lies U (P.top a)) (t : Q.top = fun a => lat m • P.top a) (p : P.bot = fun a => twist θ (P.top a))
    (q : Q.bot = fun a => twist θ (Q.top a)) : Q.mod.ranks = rk m • P.mod.ranks := by
  funext b
  have k {γ : Type} [Fintype γ] (d : γ → κ → ℕ) : Lies U (Lin.Sub.sigma fun i => P.top (d i)) := (Lies U).sigma fun _ => l _
  have e {γ : Type} [Fintype γ] (d : γ → κ → ℕ) : (Lin.Sub.sigma fun i => lat m • P.top (d i)) = lat m • .sigma fun i => P.top (d i) := by
    have s {α : Type} [Finite α] {X : K.Mod α} (h : Lies U X) : lat m • X = X ⊓ (sub m).pow α := lat_smul
    simp only [s (k d), s (l _)]; ext; simp [forall_and, Sigma.forall]
  have f := on_blockMap (U := U) (f := fun i j => R.act (b.src i) (b.tgt j) (b.entry i j)) fun i j => h (b.mem i j)
  have x := Lies.act (k b.src) f; have y := k b.tgt
  rw [Pi.smul_apply, Rep.Lattice.ranks_eq, Rep.Lattice.ranks_eq, p, q, t]
  beta_reduce
  rw [← hom_sigma (twist θ), ← hom_sigma (twist θ), e b.src, e b.tgt, act_lat_smul o f (k b.src), ← smul_twist, len_smul_right _ _ _
    ((Rep.Lattice.image_le P.upper b).trans_within (within_twist θ _)) (Lies.apart (lies_lat.2 o) x disjoint_compl_left) (Lies.apart (lies_lat.2 o) (lies_twist.2 y) disjoint_compl_left)]
  simp

end

section
variable (M : Piece K S) (o : On Uᶜ m) (h : ∀ {a b s}, s ∈ A.hom a b → On U (M.R.act a b s).graph) (v : ∀ a, On U (M.V a))

abbrev times : Piece K S := .mk (V := fun a => M.V a ⊓ m.pow _) M.adic <| Rep.stable_iff.2
  ⟨fun a b s k => le_inf (by grw [inf_le_left, M.stable.image_le k]) (by grw [inf_le_right, image_pow_le (On.indep_compl (h k) o)]),
    fun a => inf_le_of_left_le ((Rep.stable_iff.1 M.stable).2 a)⟩

include v

theorem ranks_times (θ) : ((times M o h).lattice.cut θ).mod.ranks = rk m • (M.lattice.cut θ).mod.ranks :=
  ranks_smul o h (θ := |θ|) (fun a => lies_lat.2 (v a)) (funext fun a => by have := v a; exact (lat_smul_lat).symm) rfl rfl

theorem times_spec (r : ∀ W, M.defect W = 0) : (∀ W, (times M o h).defect W = 0) ∧ ∀ {ν} {F : Functional S ν W}, F.IsLong → (times M o h).number F = rk m * M.number F := by
  have k (W) : (times M o h).defect W = 0 := tendsto_nhds_unique ((times M o h).lattice.tends.defect W) (by
    simpa [defect_of_ranks (ranks_times M o h v _), mul_div_assoc, show A.defect W M.stable.mod = 0 from r W] using (M.lattice.tends.defect W).const_mul (rk m))
  exact ⟨k, fun long => tendsto_nhds_unique (Piece.tendsto_number _ k long) (by
    simpa only [ranks_times M o h v, Functional.smul, mul_div_assoc] using (M.tendsto_number r long).const_mul (rk m))⟩

end

abbrev plainRep (ρ : A.B →+* K.Map α α) : Rep K A.degrees fun _ => α := ⟨fun _ _ => ρ, fun _ _ => map_add .., fun _ _ => map_mul ..⟩

variable {ρ : A.B →+* K.Map α α} {X : (κ → ℕ) → K.Mod α}

theorem stable_plain (h : ∀ d, ∀ s ∈ A.sec d, ∀ a, (ρ s).act (X a) ≤ X (a + d)) : ((plainRep ρ).map sub).Stable X :=
  ⟨fun m x => by obtain rfl | ⟨d, rfl, k⟩ := Lifting.Forms.hom_cases m; exacts [by simp, h d _ k _ ((mem_act _).2 ⟨_, x, rfl⟩)], by simp⟩

abbrev plainCut (h : ((plainRep ρ).map sub).Stable X) (p : 0 ≤ θ) : ((plainRep ρ).map sub).Pair :=
  ⟨X, _, h, h.twist θ, fun _ => twist_le _ p, fun _ => within_twist ..⟩

theorem homology_plain (h : ((plainRep ρ).map sub).Stable X) (p : 0 ≤ θ) {a} {x : Fin n → A.B} (c : A.degrees.IsChain a x) :
    (plainCut h p).mod.homology a x = koszul θ (ρ <| x ·) fun I => X (a #I) := by
  rw [Mod.homology, ← Mod.ranks_koszul _ c, Rep.Lattice.ranks_eq, koszul, Diagonal.hom, Diagonal.size, hom_sigma, len_sigma _ _ fun _ => within_twist ..]
  simp only [IsChain.block, map_sum, apply_ite ρ, map_zsmul, map_zero, Rep.Pair.len_mod]; rfl

set_option maxHeartbeats 800000 in
variable (ι κ n W) in
theorem exists_glue : ∃ V : ℕ, ∃ c > 0, ∀ {A : Nets κ n} {S : ι → A.Parts} {ν} {F : Functional S ν W} (M : Piece K S) {Z} (s : M.R.Stable Z) {ρ : A.B →+* SideOperator K} {X θ}
    (h : ((plainRep ρ).map sub).Stable X) (p : 0 < θ) {φ}, F.IsLong → Z ≤ M.V → (∀ W, M.defect W = 0) → (∀ W, Piece.defect ⟨M.adic, s⟩ W = 0) → (plainRep ρ).IsSmall S →
    M.R.Commutes (plainRep ρ) φ M.V → (∀ a, (φ a).image (M.V a) ≤ span (X a) ∧ (φ a).image (Z a) ≤ core (X a)) →
    (∀ a ∈ window κ V, span (X a) ≤ (φ a).image (M.V a) ∧ exc (M.V a) (Z a) ≤ freeRk (X a)) →
    |θ * (M.number F - Piece.number ⟨M.adic, s⟩ F) - F (plainCut h p.le).mod.ranks| ≤ c * A.defect V (plainCut h p.le).mod := by
  obtain ⟨V, near⟩ := Adds.nearIso.{1, 0} ι κ n W
  refine ⟨V, (W + 1) * V + 1, by positivity, fun {A S ν F} M Z s ρ X θ h p φ long le r r' small comm eq size => le_of_forall_pos_le_add fun ε pos => ?_⟩
  obtain ⟨R, π, adic, c, -, k⟩ := Piece.exists_quot ⟨M.adic, s⟩
  let f : M.Hom ⟨adic, M.stable.image (c.mono le_top)⟩ := ⟨π, c.mono le_top, fun _ => le_rfl⟩
  have ker : f.kernel = ⟨M.adic, s⟩ := by simp only [Piece.Hom.kernel, f, (k _).1, inf_eq_right.2 (le _)]
  have reg {M : Piece K S} (h : ∀ W, M.defect W ≤ 0) : Piece.Regular (S := fun _ : Unit => S) ⊤ 1 fun _ => M := fun W => by
    simp only [(h W).antisymm (M.defect_nonneg W)]; exact Asymptotics.isLittleO_zero ..
  have zero {x : ℝ} (h : (fun _ : Unit => x) =o[⊤] (1 : Unit → ℝ)) : x = 0 := Asymptotics.isLittleO_const_const_iff.1 h
  have img := reg (M := f.image) fun W => by simpa only [ker, r, r', add_zero] using (f.defect_le W).2.2
  have add := zero (Piece.number_add (fun _ => f) (fun _ => long) (reg fun W => by rw [ker, r']) img)
  obtain ⟨δ, δ₀, lt⟩ := exists_pos_mul_lt pos ((W + 1) * V * (#(window κ V) * (2 * θ)))
  obtain ⟨T, t⟩ := ((eventually_all_finset (window κ V)).2 fun a m => eventually_twist (η := δ) (X := X a) (Y := (φ a).act (lat (M.V a)) ⊔ sub (core (X a))) (by simp)
    (δ₀.trans_eq' (excess_eq_zero₂.2 (by simpa using le_sup_of_le_left (size a m).1)).symm)).exists
  let L (a) := lat (M.V a) ⊓ (φ a).submodulePreimage (twist T (X a))
  have top (t a) : twist t (L a) ≤ sub (M.V a) := twist_le_sub.2 (inf_le_of_left_le (lat_le_sub _))
  have st : (M.R.map sub).Stable L := M.lattice.stable.preimage ((comm.map sub).mono fun _ => lat_le_sub _) (h.twist T)
  have c' (Y) : (M.R.map sub).Commutes (R.map sub) (fun a => sub.onMap (π a)) Y := (c.map sub).mono fun _ => by simp
  have int (a) : (π a).act (L a) ≤ ball 0 := (act_mono _ (inf_le_of_left_le (lat_le_ball _))).trans (k a).2.1
  have Λ : R.Lattice f.image.V fun a => (π a).act (L a) := ⟨f.image.stable, st.image (c' _), fun a => (int a).within, fun a => by
    simp only [span_act, L, Hom.map_inf, span_lat, span_preact, span_twist, inf_eq_left.2 (image_le_iff.1 (eq a).1)]; rfl⟩
  have num := zero (img.lattice (fun _ => long) (fun _ => Λ) fun _ => int)
  let P : (M.R.map sub).Pair := ⟨_, _, st.twist (-T), (st.twist (-T + |θ|)).sup ((st.twist (-T)).inf (s.map sub)),
    fun _ => sup_le (twist_le_twist (by simp) le_rfl) inf_le_left, fun _ => Within.trans_le (by simp) le_sup_left⟩
  have z (a) : sub (Z a) = sub (π a).ker := congrArg _ (k a).1.symm
  have u : P.Sends (Λ.layer (-T) θ) _ := (c' _).sends (fun a => (act_twist ..).le) fun a => act_le_iff.2 (by
    change _ ⊔ _ ⊓ sub (Z a) ≤ (π a).submodulePreimage (twist _ _); grw [← act_twist, preact_act, inf_le_right, z])
  have := u.isIso (fun a => by
    change twist _ (L a) ⊓ (π a).submodulePreimage (twist _ _) ≤ _
    rw [← act_twist, preact_act, ← z, inf_comm, sup_inf_assoc_of_le _ (twist_le_twist (by simp) le_rfl), inf_comm]; rfl) fun a => le_sup_of_le_left (act_twist ..).ge
  have ranks : P.mod.ranks = (1 : ℝ) • (Λ.cut θ).mod.ranks := by rw [one_smul, Mod.ranks_congr (CategoryTheory.asIso u.hom), Λ.ranks_layer]
  have image (t a) : (φ a).act (twist t (L a)) = twist t ((φ a).act (lat (M.V a))) ⊓ twist (t + T) (X a) := by rw [act_twist, act_inf_preact, Hom.map_inf, twist_twist]
  have v : P.Sends (plainCut h p.le) _ := ((comm.map sub).mono (top _)).sends (fun a => (image ..).trans_le (by simp)) fun a => (act_sup ..).trans_le <|
    sup_le ((image ..).trans_le (by simp [abs_of_pos p])) ((act_mono _ inf_le_right).trans ((act_sub ..).trans_le (sub_le_twist.2 (le_core_iff.1 (eq a).2))))
  have x := near F.valid.toAdds v.hom (M.adic.tors (θ := |θ|) fun _ => le_sup_of_le_left (by simp [P, add_comm])) (small.tors fun _ => le_rfl)
  grw [sum_le_card_nsmul _ _ (2 * θ * δ) fun a m => by
    have n := ((((t a m).twist (-T)).inf (X a)).mono (X' := X a) (Y' := (φ a).act (twist (-T) (L a)) ⊔ sub (core (X a))) (by simp) (by
      rw [image, Hom.map_sup, twist_sub, ← inf_sup_assoc_of_le _ (sub_core_le _), inf_comm]; simp)).out_le p.le
    rw [out, sup_assoc, sup_eq_right.2 (show sub (core (X a)) ≤ twist θ (X a) from sub_le_twist.2 (sub_core_le _)), twist_zero, len_self] at n
    have s := size_eq (θ := θ) (show (φ a).act (twist (-T) (L a)) ≤ X a from v.top a)
    have l : Diagonal.size |θ| ((π a).act (L a)) ≤ Diagonal.size θ (X a) := by
      grw [abs_of_pos p, size_eq_mul p.le, size_eq_mul p.le, freeRk_le, Λ.span_eq, ← (size a m).2, Lin.Map.rk_image, (k a).1]
    rw [isoError_eq_sub, Mod.len_of_ranks ranks, one_mul, v.rank_hom, Rep.Pair.len_mod, Rep.Pair.len_mod]
    change Diagonal.size |θ| _ + Diagonal.size θ (X a) - 2 * len ((φ a).act (twist (-T) (L a))) (twist θ (X a)) ≤ _
    linarith only [n, s, l]] at x
  have y := Λ.abs_number_sub_le adic long p
  rw [sub_eq_zero.1 num, ← sub_eq_zero.1 add, ker, sub_div' p.ne', abs_div, abs_of_pos p, ← mul_div_assoc, div_le_div_iff_of_pos_right p, mul_comm] at y
  rw [defect_of_ranks ranks, ranks, one_smul, one_mul, nsmul_eq_mul] at x
  grw [abs_sub_le _ (F (Λ.cut θ).mod.ranks), y]
  linarith only [mul_le_mul_of_nonneg_left x W.cast_add_one_pos.le, lt, A.defect_nonneg V (plainCut h p.le).mod, A.defect_nonneg W (Λ.cut θ).mod,
    mul_nonneg W.cast_nonneg (abs_nonneg (F (Λ.cut θ).mod.ranks - F (plainCut h p.le).mod.ranks))]

end SteinbergForms.Crossing.Diagonal
