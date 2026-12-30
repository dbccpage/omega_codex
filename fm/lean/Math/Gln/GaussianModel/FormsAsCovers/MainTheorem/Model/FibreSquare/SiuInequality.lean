import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.MajorantSeries
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Main

noncomputable section
namespace FormsAsCovers.Summit.Square
open Grand Grand.Toric Grand.Place FormsAsCovers.Graph Topology GaussianTensorProducts.Product.Transfer
open Filter hiding map map_map map_sup
open Chow (of map)

variable {E E' E₀ : Type} [AddCommGroup E] [AddCommGroup E'] [AddCommGroup E₀] {m a d e : ℕ} {Z : Numbers E a} {Y : Numbers E' m} {f : E →+ E'} {U A D : Val E → ℝ}

def Transfers (Z : Numbers E a) (Y : Numbers E' m) (d : ℕ) (f : E →+ E') : Prop := ∀ ⦃U A⦄ φ, IsPolytope U → IsFree A →
  top Z (of (U ⊔ lin φ) + A) < top Z (of U + A) + top Z A → ∀ ⦃H⦄, IsFree H → Y.num (map f (of (U ⊔ lin φ)) * H ^ d) ≤ Y.num (map f (of U + A) * H ^ d)

theorem hasDerivAt_top (Y : Numbers E (d + 1)) (x H) : HasDerivAt (fun s : ℝ => top Y (s • x + H)) ((d + 1) * Y.num (x * H ^ d)) 0 := by
  simp only [top, add_pow, smul_pow, smul_mul_assoc, map_sum, map_smul, smul_eq_mul, ← nsmul_eq_mul', map_nsmul]
  convert HasDerivAt.fun_sum fun i _ => ((hasDerivAt_pow i (0 : ℝ)).mul_const (Y.num (x ^ i * H ^ (d + 1 - i)))).fun_const_smul ((d + 1).choose i) using 1
  rw [Finset.sum_eq_single_of_mem 1 (by simp) (by rintro (_ | _ | i) <;> simp)]; simp

theorem le_of_top (Y : Numbers E (d + 1)) {x y H} (h : ∀ t : ℕ, top Y ((t : ℝ) • H + x) ≤ top Y ((t : ℝ) • H + y)) : Y.num (x * H ^ d) ≤ Y.num (y * H ^ d) := by
  have k (x) := (hasDerivAt_top Y x H).tendsto_slope_zero_right.comp Variety.tendsto_inv_nat
  refine le_of_mul_le_mul_left (le_of_tendsto_of_tendsto (k x) (k y) ((eventually_gt_atTop 0).mono fun t p => ?_)) (by positivity)
  have := mul_le_mul_of_nonneg_left (h t) (show 0 ≤ (t : ℝ)⁻¹ ^ (d + 1) by positivity)
  simp only [← top_smul, smul_add, inv_smul_smul₀ (show (t : ℝ) ≠ 0 by positivity), add_comm H] at this
  simp only [Function.comp_apply, zero_add, zero_smul, smul_eq_mul]; gcongr

section
open GaussianFoundations.Laurent QuaternionForms Tests.Sec
variable {K : Type} [OpField K] [Algebra ℚ K] [Module ℚ E]

theorem exists_cancel (X : Variety K E m) (u : IsPolytope U) {φ} (h : X.vol (U ⊔ lin φ + A) < X.vol (U + A) + X.vol A) :
    ∃ σ, IsUnit σ ∧ σ ∈ X.𝒜 A ∧ X.unit φ * σ ∈ X.𝒜 (U + A) := by
  obtain ⟨ξ, ⟨i, j⟩, n⟩ : ∃ ξ ∈ X.Γ A ⊓ (X.Γ (U + A)).comap (X.act (X.unit φ)), ξ ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot fun z => h.not_ge <| by
    have p (D) : 0 ≤ X.vol D := ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_le_ofReal_iff (p _), ENNReal.ofReal_add (p _) (p _), ← X.Rk_Γ, ← X.Rk_Γ, ← X.Rk_Γ,
      ← Rk.add_of_le (X.Γ_mono (show U + A ≤ U ⊔ lin φ + A by gcongr; exact le_sup_left)) bot_le, add_comm]
    gcongr ?_ + _
    rw [← z, Rk.self_inf, ← Rk.map_left]
    exact Rk.mono_left (map_le_Γ (X.unit_mem fun _ => le_sup_right) _)
  obtain ⟨b, m, e, unit⟩ := X.exists_isUnit (κ := Unit) (g := fun _ => ![X.unit φ, -1]) (p := ![1, 0]) (D := ![A, U + A]) (ξ := ![ξ, X.unit φ • ξ])
    (by simp [X.commute_unit]) (by simp) (Fin.forall_fin_two.2 ⟨i, j⟩) (by simp) (by simpa)
  exact ⟨b 0, by simpa using unit, m 0, (show b 1 = X.unit φ * b 0 by simpa [add_neg_eq_zero, eq_comm (a := b 1)] using e ()) ▸ m 1⟩

theorem transfers_variety (X : Variety K E (d + 1)) : Transfers X.numbers X.numbers d (.id E) := by
  rintro U _ φ u ⟨A, a, -, rfl⟩ lt _ ⟨H, h, -, rfl⟩
  have eq {D} (p : IsPolytope D) : X.vol D = top X.numbers (of D) / (d + 1).factorial := X.vol_eq p
  have v := u.sup (isPolytope_lin φ)
  obtain ⟨σ, unit, i, j⟩ := exists_cancel X u (A := A) (φ := φ) <| by
    rw [eq (v.add a), eq (u.add a), eq a, ← add_div, Chow.of_add v.toric a.toric, Chow.of_add u.toric a.toric]; gcongr
  have key {Q} (q : IsPolytope Q) : X.vol (Q + (d + 1 + 1) • (U ⊔ lin φ)) ≤ X.vol (U + A + (Q + (d + 1) • (U ⊔ lin φ))) := by
    refine ENNReal.toReal_mono (Rk_ne_top (X.fg_Γ _) _) ?_
    rw [← Rk.map_eq (f := X.act σ) fun _ _ => unit.smul_left_cancel.1, Submodule.map_bot]
    refine Rk.mono_left (Submodule.map_le_iff_le_comap.2 ((skoda X u (isPolytope_lin φ) q).trans (sup_le (fun ξ m => ?_) ?_)))
    · exact X.Γ_mono (le_of_eq (by abel)) (i _ _ m)
    refine le_trans (le_of_eq (.trans (congrArg _ (add_comm ..)) (X.map_Γ φ _).symm)) (Submodule.map_le_iff_le_comap.2 fun ξ m => ?_)
    have := j _ _ m
    rwa [X.commute_unit, mul_smul] at this
  have := le_of_top X.numbers (H := of H) (x := (d + 1) • of (U ⊔ lin φ) + of (U ⊔ lin φ)) (y := (d + 1) • of (U ⊔ lin φ) + (of U + of A)) fun t => by
    have := key (h.nsmul t)
    generalize U ⊔ lin φ = V at *
    rw [eq (by fun_prop), eq (by fun_prop), div_le_div_iff_of_pos_right (by positivity)] at this
    have := u.toric; have := v.toric; have := a.toric; have := h.toric
    convert ‹top _ _ ≤ _› using 2 <;> simp (disch := fun_prop) only [Chow.of_add, Chow.of_nsmul] <;> module
  simpa only [Chow.map_id, AlgHom.id_apply, add_mul, map_add, add_le_add_iff_left] using this

end

theorem map_sup (u : IsPolytope U) (f : E →+ E') (φ) : map f (of (U ⊔ lin φ)) = of ((fun G => U (G.comp f)) ⊔ lin (f φ)) := Chow.map_of _ (u.sup (isPolytope_lin φ)).toric

theorem top_comap (Z : Numbers E a) (g : E₀ →+ E) (x) : top (Z.comap g) x = top Z (map g x) := by simp [top]

theorem map_map (f : E →+ E') (g : E₀ →+ E) (x) : map f (map g x) = map (f.comp g) x := by rw [Chow.map_comp]; rfl

theorem Transfers.comap (h : Transfers Z Y d f) (g : E₀ →+ E) : Transfers (Z.comap g) Y d (f.comp g) := fun U A φ u a l H k => by
  simp only [← map_map]
  simp only [top_comap, map_add (map g), map_sup u, Chow.map_of g u.toric] at l ⊢
  exact h _ (u.comp g) (a.map g) l k

theorem eventually_lift (u : IsPolytope U) : ∀ᶠ s : Finset E in atTop, ∀ {E₀ : Type} [AddCommGroup E₀] (g : E₀ →+ E), ↑s ⊆ Set.range g →
    ∃ V, IsPolytope V ∧ (fun G : Val E => V (G.comp g)) = U := by
  obtain ⟨s, n, rfl⟩ := u
  filter_upwards [eventually_ge_atTop s] with t l E₀ _ g h
  exact ⟨fun G => s.sup' n (G <| Function.invFun g ·), .fun_finsetSup' _ fun _ _ => by fun_prop,
    funext fun G => Finset.sup'_congr _ rfl fun _ m => congrArg G (Function.invFun_eq (h (l m)))⟩

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent in open scoped Grand.Volume in
theorem transfers_compositum {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Volume.Exact k] {J : Type} [Fintype J] [DecidableEq J] {𝓕 : J → Powers.Factor}
    {φ : Powers.Flow k} (𝓚 : Powers.Compositum 𝓕 φ) [Variety.HasPoints (Op k.lin) (Op Ω)] [Algebra ℚ (Op k.lin)] {R} (𝓢 : 𝓚.smallness.Stable Variety.late (𝓚.ruler R))
    (e : 𝓢.D = m) : m = d + 1 → Transfers (𝓚.numbers 𝓢 e) (𝓚.numbers 𝓢 e) d (.id _) := by
  rintro rfl U _ ψ u ⟨A, a, -, rfl⟩ lt _ ⟨H, h, -, rfl⟩
  let _ := Variety.algebraAlong ℚ (Variety.emb (Op k.lin) (Op Ω))
  obtain ⟨s, x, y, z, w⟩ := ((eventually_lift u).and ((eventually_lift a).and ((eventually_lift h).and (eventually_ge_atTop {ψ})))).exists
  obtain ⟨M, sub⟩ := 𝓚.exists_model 𝓢 e d.succ_pos s
  clear u a h
  obtain ⟨⟨U, u, rfl⟩, ⟨A, a, rfl⟩, ⟨H, h, rfl⟩, ψ, rfl⟩ := And.intro (x _ sub) (And.intro (y _ sub) (And.intro (z _ sub) (sub (w (Finset.mem_singleton_self ψ)))))
  have := transfers_variety M.X ψ u (free_of a)
  simp only [M.numbers, top_comap, map_add, Chow.map_id, AlgHom.id_apply, map_sup u, Chow.map_of _ u.toric, Chow.map_of _ a.toric] at this
  simpa only [Numbers.comap_num, map_mul, map_pow, map_add, Chow.map_id, AlgHom.id_apply, map_sup u, Chow.map_of _ u.toric, Chow.map_of _ a.toric,
    Chow.map_of _ h.toric, AddMonoidHom.comp_id, AddMonoidHom.id_apply] using this lt (free_of h)

theorem Transfers.of_leads (h : Transfers Y Y d (.id E')) (l : Leads Z Y f) : Transfers Z Y d f := fun U A φ u fa lt H k => by
  obtain ⟨R, r, c, pos, lim⟩ := l
  have v := u.sup (isPolytope_lin φ)
  refine ge_of_tendsto (by simpa only [add_zero] using (tendsto_const_div_atTop_nhds_zero_nat (Y.num (R * H ^ d))).const_add (Y.num (map f (of U + A) * H ^ d))) ?_
  filter_upwards [(lim ((free_of v).add fa)).eventually_lt ((lim ((free_of u).add fa)).add (lim fa)) (by nlinarith), eventually_gt_atTop 0] with t lt z
  have e : of (t • U ⊔ lin (t • φ)) = (t : ℝ) • of (U ⊔ lin φ) := by
    rw [← Chow.of_natCast_smul v.toric]; exact congrArg _ (funext fun G => by simp [lin, mul_max_of_nonneg])
  have := h (f (t • φ)) ((u.nsmul t).comp f) (((fa.map f).nat t).add r)
  rw [← map_sup (u.nsmul t), e, ← Chow.map_of f (u.nsmul t).toric, Chow.of_nsmul u.toric, ← Nat.cast_smul_eq_nsmul ℝ t] at this
  rw [← add_div, div_lt_div_iff_of_pos_right (by positivity)] at lt
  replace := this (by simpa only [map_add, map_smul, smul_add, add_assoc] using lt) k
  simp only [Chow.map_id, AlgHom.id_apply, map_add, map_smul, add_mul, smul_mul_assoc, smul_eq_mul] at this ⊢
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]; linarith

namespace Transfers
variable (h : Transfers Z Y d f)
include h

theorem below {φ} (u : IsPolytope U) (p : IsPolytope A) (l : top Z (of (U ⊔ lin φ + A)) < top Z (of (U + A)) + top Z (of A)) {H} (k : IsFree H) :
    Y.num (map f (of (lin φ - U)⁺) * H ^ d) ≤ Y.num (map f (of A) * H ^ d) := by
  have v := (u.sup (isPolytope_lin φ)).toric
  rw [Chow.of_add v p.toric, Chow.of_add u.toric p.toric] at l
  rw [show (lin φ - U)⁺ = U ⊔ lin φ - U by rw [sup_sub, sub_self, sup_comm]; rfl, Chow.of_sub v u.toric]
  simpa [sub_mul, add_mul, add_comm] using h φ u (free_of p) l k

variable [Module ℚ E] (big : ∃ A, IsFree A ∧ 0 < top Z A)
include big

theorem exists_below (dim : a = e + 1) (Q) : ∃ A, IsPolytope A ∧ ∃ C, ∀ {φ M}, Below Z e Q (fun G => |G φ|) M → Below Y d A (fun G => |G (f φ)|) (C * M) := by
  subst dim
  obtain ⟨_, ⟨A, p, -, rfl⟩, pos⟩ := big
  have eq {E : Type} [AddCommGroup E] (φ : E) : of (fun G : Val E => |G φ|)⁺ = (2 : ℝ) • of (seg φ) := by
    rw [two_smul, ← Chow.of_add (isPolytope_seg φ).toric (isPolytope_seg φ).toric, ← Chow.of_sub_unit ((isPolytope_seg φ).add (isPolytope_seg φ)).toric φ]
    exact congrArg _ (funext fun G => by simp [seg]; grind)
  refine ⟨_, p.comp f, (e + 1) * Z.num (of Q * of A ^ e) / top Z (of A), fun {φ M} b => ⟨by fun_prop, fun {H} k => ?_⟩⟩
  have size := b.le p
  simp only [eq, smul_mul_assoc, map_smul, smul_eq_mul] at size ⊢
  have z := num_nonneg' Z (isPolytope_seg φ) (pow_mem (of_mem_nef p) e)
  obtain ⟨t, -, lt, lim⟩ := Real.exists_seq_rat_strictAnti_tendsto ((e + 1) * Z.num (of (seg φ) * of A ^ e) / top Z (of A))
  have key (i) : Y.num (of (seg (f φ)) * of H ^ d) ≤ t i * Y.num (of (fun G => A (G.comp f)) * of H ^ d) := by
    have o : (0 : ℝ) < t i := (lt i).trans_le' (by positivity)
    have := h φ .zero ((free_of p).rat (t := t i) (mod_cast o))
    rw [show 0 ⊔ lin φ = seg φ from sup_comm .., Chow.of_zero, zero_add, ← one_smul ℝ (of (seg φ)), top_add_seg] at this
    refine le_of_eq_of_le ?_ ((this ?_ (free_of k)).trans_eq (by simp [Chow.map_of _ p.toric]))
    · rw [one_smul, Chow.map_of _ (isPolytope_seg φ).toric]; rfl
    simp only [top_smul, smul_pow, mul_smul_comm, map_smul, smul_eq_mul, pow_succ]
    nlinarith [mul_lt_mul_of_pos_left ((div_lt_iff₀ pos).1 (lt i)) (pow_pos o e)]
  grw [ge_of_tendsto' (lim.mul_const _) key, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (num_nonneg' Y (p.comp f) (pow_mem (of_mem_nef k) d))
  field_simp; linarith

theorem major (dim : a = e + 1) {φ} : Major Z e φ → Major Y d (f ∘ φ)
  | ⟨Q, _, _, s, b⟩ => let ⟨A, p, C, k⟩ := h.exists_below big dim Q; ⟨A, p, _, s.mul_left C, (k <| b ·)⟩

omit big
variable [Module ℝ E] (W : Spread Z e)

theorem exists_small {ψ} (t : IsToric D) (l : ∀ G ∈ W.S, G ψ ≤ 0 → D G ≤ total W.φ G) : ∃ T : ℕ → Val E → ℝ, (∀ k, IsToric (T k)) ∧ 0 ≤ T ∧
    (∀ k G, Converges W.φ G → G ψ ≤ 0 → D G ≤ total W.φ G + T k G) ∧ ∀ H, IsFree H → ∀ η > 0, ∃ k, Y.num (map f (of (T k)) * H ^ d) ≤ η := by
  obtain ⟨_, U, ⟨s, n, rfl⟩, u, rfl⟩ := t
  obtain ⟨_, ⟨A, p, -, rfl⟩, pos⟩ := W.big
  have q (j : ℕ) := p.ratCast_smul (q := 1 / (j + 1)) (by positivity)
  choose k N gap using fun (j : ℕ) (φ : s) => W.exists_gap u (isPolytope_lin φ.1) (q j) (ψ := ψ)
    (fun G m z => (Finset.le_sup' G φ.2).trans (sub_le_iff_le_add'.1 (l G m z))) (ε := top Z (of (((1 / (j + 1) : ℚ) : ℝ) • A)))
    (by rw [Chow.of_ratCast_smul p.toric, top_smul]; positivity)
  have b (j φ) : IsPolytope (U + partialSum W.φ (N j φ) + k j φ • fun G : Val E => max (G ψ) 0) := (u.add (isPolytope_partialSum ..)).add (.nsmul (by fun_prop) _)
  have t (j) (φ : s) := ((isPolytope_lin φ.1).toric.sub (b j φ).toric).posPart
  refine ⟨_, fun j => .sum (s := .univ) fun φ _ => t j φ, fun _ => Finset.sum_nonneg fun _ _ => posPart_nonneg _, fun j G c z => ?_, fun H fr η o => ?_⟩
  · obtain ⟨φ, m, e⟩ := s.exists_mem_eq_sup' n G
    grw [Finset.sum_apply, ← Finset.single_le_sum (fun _ _ => posPart_nonneg _) (Finset.mem_univ (⟨φ, m⟩ : s)), Pi.posPart_apply, ← le_posPart]
    have : partialSum W.φ (N j ⟨φ, m⟩) G ≤ total W.φ G := c.sum_le_tsum _ (by simp)
    simp only [Pi.sub_apply, e, Pi.add_apply, Pi.smul_apply, max_eq_right z, smul_zero, show lin φ G = G φ from rfl]; linarith
  refine (((tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (Y.num (map f (of A) * H ^ d))).const_mul (s.card : ℝ)).eventually_le_const (by simpa using o)).exists.imp
    fun j => le_trans ?_
  rw [Chow.of_sum fun φ _ => t j φ, map_sum, Finset.sum_mul, map_sum]
  refine (Finset.sum_le_sum fun φ _ => h.below (b j φ) (q j) (gap j φ) fr).trans_eq ?_
  rw [Chow.of_ratCast_smul p.toric]; simp

theorem livesOn (dim : m = d + 1) {S : Set (Val E')} (lives : LivesOn Y S) {C : Set (Val E)} (sep : Separable W.φ C) (ψ : E) :
    LivesOn Y {G ∈ S | G.comp f ∈ C → Converges W.φ (G.comp f) → G (f ψ) ≤ 0 →
      ∀ D, IsToric D → (∀ G ∈ W.S, G ψ ≤ 0 → D G ≤ total W.φ G) → D (G.comp f) ≤ total W.φ (G.comp f)} := by
  subst dim
  obtain ⟨I, sub, count, all⟩ := sep.exists_countable_inequalities (T := {D | IsToric D ∧ ∀ G ∈ W.S, G ψ ≤ 0 → D G ≤ total W.φ G}) fun _ => And.left
  have := count.to_subtype
  choose T t pos le small using fun D : I => h.exists_small W (sub D.2).1 (sub D.2).2
  refine (livesOn_inter lives (fun D k => (t D k).comp f) (fun D k G => pos D k _) (by simpa only [Chow.map_of _ (t _ _)] using small)).mono
    fun G => .imp_right fun k m c z D a b => all _ m (fun D i => le_of_forall_pos_le_add fun η o => ?_) D ⟨a, b⟩
  obtain ⟨j, lt⟩ := k ⟨D, i⟩ η o
  linarith [le ⟨D, i⟩ j _ c z]

end Transfers
end FormsAsCovers.Summit.Square
