import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.RankAsLengthLimit
import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.LagrangeInterpolation
import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Lines.RankDrop

noncomputable section
namespace RankTwoForms.Congruence.Fibre.Lines.Thin
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Finset Polynomial Points.Grid Component.JetRanks
open Integers.Orbits (Ordinary red_le_preimage)

section
variable {K : Lin} [Tensor K] {ρ ι κ : Type} [Fintype ρ] [Finite ι] [Finite κ] {N X X' : K.Sub ι} {E : ρ → K.Sub ι}

theorem excess_top_sup_eq_sub (X Y : K.Sub ι) : exc ⊤ (X ⊔ Y) = exc ⊤ X - exc Y X := by simp [exc, sup_comm]

theorem excess_preimage_preimage_le (f : K.Map ι κ) (X Y) : exc (f.preimage X) (f.preimage Y) ≤ exc X Y := by
  rw [← excess_image₂]; exact excess_mono₃ (Lin.Map.image_le_iff.2 le_rfl) le_rfl

theorem excess_inf_inf_le_sum₂ (E D : ρ → K.Sub ι) : exc (univ.inf E) (univ.inf D) ≤ ∑ r, exc (E r) (D r) :=
  (excess_finsetInf_le_sum₄ ..).trans (sum_le_sum fun _ m => excess_mono₃ (inf_le m) le_rfl)

def coker (N : K.Sub ι) (E : ρ → K.Sub ι) : ℝ := ∑ r, exc ⊤ (E r) - exc N (univ.inf E)

theorem coker_le_add {f : K.Map ι ι} (n : N ≤ f.preimage N) (e : ∀ r, E r ≤ f.preimage (E r)) (x : X ≤ f.preimage X') :
    coker N (E · ⊔ X') ≤ coker N (E · ⊔ X) + coker N (E · ⊔ f.image ⊤) := by
  have a := coker_le (N := N) (E := (E · ⊔ X)) (D := (f.preimage <| E · ⊔ X')) univ le_top fun r =>
    sup_le ((e r).trans (f.preimage_mono le_sup_left)) (x.trans (f.preimage_mono le_sup_right))
  have b := coker_le (N := N) (E := (E · ⊔ f.image ⊤)) (D := (E · ⊔ X' ⊔ f.image ⊤)) univ le_top fun r => sup_le_sup_right le_sup_left _
  have c := excess_mono₃ (le_inf (Lin.Map.image_le_iff.2 n) (Finset.le_inf (s := univ) (f := (E · ⊔ X' ⊔ f.image ⊤)) fun r _ =>
    le_sup_of_le_right (f.image_mono le_top))) (le_refl (univ.inf (E · ⊔ X')))
  rw [show univ.inf (f.preimage <| E · ⊔ X') = f.preimage (univ.inf (E · ⊔ X')) by ext; simp, ← excess_image₂] at a
  rw [excess_eq_rank_sub_rank_inf₂ (N ⊓ _), inf_assoc, inf_eq_right.2 (inf_mono_fun fun r _ => le_sup_left)] at c
  simp only [← excess_image₂, excess_top_sup_eq_sub (_ ⊔ X'), sum_sub_distrib] at a b
  unfold coker; linarith [excess_eq_rank_sub_rank_inf₂ N (univ.inf (E · ⊔ X')), excess_eq_rank_sub_rank_inf₂ N (univ.inf (E · ⊔ X' ⊔ f.image ⊤))]

end

theorem exists_value_raise {Z A : Type} [CommRing Z] [CommRing A] [Algebra Z A] (y : A) {z d : A} (h : IsCoprime d z) (L Q k : ℕ) : ∃ u, ∀ F,
    z ^ L ∣ value Z L Q y (fun l => z ^ l * d ^ (L - 1 - l)) (ofOper (X ^ k * · : Z[X] → _) F) - u * value Z L Q y (fun l => z ^ l * d ^ (L - 1 - l)) F := by
  obtain ⟨v, w, e⟩ := h.pow (m := k) (n := L)
  refine ⟨z ^ k * v, fun F => ?_⟩
  simp only [value_apply, ofOper, ofMatrix_apply, Matrix.of_apply, ← pow_add, coeff_X_pow, map_sum, sum_mul]
  rw [sum_comm, mul_sum, ← sum_sub_distrib]; refine dvd_sum fun l _ => ?_
  obtain h | h := lt_or_ge (k + l) L
  · rw [Fintype.sum_eq_single ⟨k + l, h⟩ (by simp +contextual [Fin.ext_iff]), show L - 1 - l = k + (L - 1 - (k + l)) by omega]
    simp only [ite_true, one_smul]; generalize evalAt Z Q y (F l) = c, L - 1 - (k + l) = i
    exact ⟨w * (c * z ^ (k + l) * d ^ i), by linear_combination -(c * z ^ (k + l) * d ^ i) * e⟩
  rw [sum_eq_zero fun i _ => by simp [(i.2.trans_le h).ne], zero_sub, dvd_neg]
  exact (pow_dvd_pow _ h).trans (pow_add z .. ▸ mul_dvd_mul (dvd_mul_right ..) ((dvd_mul_right ..).mul_left _))

variable {τ : Scale} {Q : Width τ} {R : (τ → Motives.Qbar) → Prop} {K : Lin} [Tensor K] [ValuedField K] {B : Primes τ} {𝒜 : Ordinary Q R K} {M n : ℕ}
  {E : Plane B 𝒜 M} {κ μ ρ γ : Type} [Finite κ] [Finite μ] {ε a w : ℝ} [PolyClosed R] [Q.Linear] (G : Mesh E ρ γ n ε)

theorem on_deep : On 𝒜.sites (𝒜.res.deep κ a) := (𝒜.on_res_oper (.jet .zero (Q.len a))).preimage (Class.bot _)

theorem on_window {S} {Γ : K.Res.Sub κ} (d : Disjoint 𝒜.sites S) (o : On Sᶜ Γ) : On Sᶜ (𝒜.res.window μ Γ w a) :=
  Class.HasMap.preimage (On.compl (𝒜.on_res_oper (.mul (.X_pow (Q.short_len w)))) d.symm) (Class.sup _ o (On.compl on_deep d.symm))

theorem rankModulo_pow_sup_deep {Y Z : K.Res.Sub Unit} (y : On 𝒜.sitesᶜ Y) (z : On 𝒜.sitesᶜ Z) (p : 0 ≤ a) (l : a ≤ Nat.card μ) :
    exc (Y.pow μ) (Z.pow μ ⊔ 𝒜.res.deep μ a) = a * exc Y Z := by
  rw [exc, exc, ← sup_assoc, ← Lin.Sub.pow_sup, sup_comm, sup_comm (Z.pow μ), rk_sup_pow ⟨_, on_deep, Class.sup _ y z⟩, rk_sup_pow ⟨_, on_deep, z⟩, Acts.rk_deep _ p,
    min_eq_left l]; ring

theorem inf_pow_deep [Fintype ρ] {Z : ρ → K.Res.Sub Unit} (z : ∀ r, On 𝒜.sitesᶜ (Z r)) :
    (univ.inf fun r => (Z r).pow μ ⊔ 𝒜.res.deep μ a) ≤ (univ.inf Z).pow μ ⊔ 𝒜.res.deep μ a := fun x m => by
  refine Lin.Sub.mem_sup.2 ⟨_, ?_, _, 𝒜.res.sub_cut_mem a x, add_sub_cancel ..⟩
  have h (r) : 𝒜.res.cut μ a x ∈ (Z r).pow μ := by
    obtain ⟨y, h, u, k, rfl⟩ := Lin.Sub.mem_sup.1 (Lin.Sub.mem_finsetInf.1 m r (mem_univ r))
    rw [map_add, 𝒜.res.mem_deep.1 k, add_zero]; exact 𝒜.res.oper_mem (.jet .zero _) (𝒜.stable_res (z r)) h
  simp_all

theorem rankModulo_deep_preimage_eq_div (r) {W : K.Res.Sub μ} (o : On E.sitesᶜ W) (z : 0 ≤ a) :
    exc (𝒜.res.deep μ a) ((E.res (G.ev μ r)).preimage W) = exc (𝒜.res.deep μ a) W / n := by
  have e : (E.op (G.ev μ r)).act (tail 𝒜 μ a (ball 0)) = tail 𝒜 μ a (ball 0) ⊓ (diag μ (G.rem r)).act ⊤ := by
    rw [← E.mod_deep]; refine (le_inf (E.act_mod_le _ (.of_forall fun _ _ => ev_mem_deep)) (G.act_ev_le r)).antisymm ?_
    rw [Mesh.rem, ← E.op_compLeft, E.act_mod]
    rintro _ ⟨m, k⟩; obtain ⟨x, -, rfl⟩ := (mem_act _).1 k
    refine E.act_mod_le _ (.of_forall fun j F m => Submodule.map_mono inf_le_left (exists_ev (Nat.div_le_self ..) m)) ((mem_act _).2 ⟨_, m, ?_⟩)
    rw [← Lin.Map.comp_apply, ← Hom.onMap_comp, E.op_comp]
    congr 2; exact E.op_congr (.of_forall fun j F => funext fun l => by simp [mulJet, jet_remainder (Nat.div_le_self ..)])
  have d : On 𝒜.sites (𝒜.deep μ a) := (𝒜.on_oper (.jet .zero (Q.len a))).preimage (Class.bot _)
  rw [Mesh.act_rem, tail_ball, show ∀ (X : K.Sub μ) Y, lat X ⊓ (sub Y).pow μ = lat (X ⊓ Y.pow μ) from fun _ _ => by simp [lat, inf_right_comm]] at e
  replace e := congrArg (fib ·) e
  rw [fib_act (E.red_op _) (lat_le_ball _), fib_lat, fib_lat, red.map_inf_pow ⟨_, d, On.compl (G.on_rem r) E.disjoint⟩, red_deep z] at e
  rw [← excess_image₂, e, excess_inf_pow_left (On.compl on_deep E.disjoint.symm) o (by simpa using Point.on red (G.on_rem r)), Spec.rk_eq, Mesh.rk_rem]; rfl

theorem excess_top_preimage_eq_div (r) {W : K.Res.Sub μ} (o : On E.sitesᶜ W) : exc ⊤ ((E.res (G.ev μ r)).preimage W) = exc ⊤ W / n := by simpa using rankModulo_deep_preimage_eq_div G r o le_rfl

theorem preimage_const (r) {A : K.Sub Unit} (o : On E.allᶜ A) (z : 0 ≤ a) (l : a ≤ Nat.card μ) (l' : a ≤ Nat.card κ) :
    (red (E.fst.zeros (G.y r) n) ⊔ red A).pow μ ⊔ 𝒜.res.deep μ a = (E.res (G.ev μ r)).preimage (𝒜.res.window μ ((red A).pow κ) 0 a) := by
  have : Avoids E.all (sub A) := ⟨by sites⟩
  have o := red.on o; have y := red.on (E.fst.on_zeros (G.y r) n); have d := E.disjoint; unfold Plane.all at o
  refine eq_of_le_of_rk_le (sup_le (le_trans (b := (E.res (G.ev μ r)).preimage ((red A).pow μ)) ?_ (Lin.Map.preimage_mono _ fun x m => ?_)) ?_) ?_
  · simp only [Lin.Sub.pow_sup, ← Lax.map_pow]; refine sup_le (red_le_preimage (E.red_op _) ?_) (red_le_preimage (E.red_op _) ?_)
    · have := span.toLax.mono (E.mod_le_ker (ball 0) (a := G.ev μ r) (U := fun j => coeffs _ (jet _ (G.y r j) (E.var.Q j / n)).ker) (.of_forall fun j F m =>
        (ev_of_jet (Nat.div_le_self ..) (F' := 0) (s := 0) (by simpa using m)).trans (by simp)) (sub (A.pow μ)))
      simpa [E.mod_coeffs, Rep.zeros, Rep.space] using this
    simpa using span.toLax.mono (act_le_iff.1 (E.act_le (sub A) (G.ev μ r)))
  · exact Lin.Map.mem_preimage.2 (le_sup_left (α := K.Res.Sub κ) (𝒜.res.oper_mem (.mul (.X_pow (Q.short_len 0))) (𝒜.stable_res (by sites)) m))
  · rw [← excess_eq_zero₂, rankModulo_deep_preimage_eq_div G r (on_window d (by sites)) z, excess_eq_zero₂.2 (𝒜.res.deep_le_window le_rfl z), zero_div]
  have h := excess_top_preimage_eq_div G r (on_window (μ := μ) (Γ := (red A).pow κ) (w := 0) (a := a) d (by sites))
  have i := rankModulo_pow_sup_deep (𝒜 := 𝒜) (Z := red A) (Class.top _) (by sites) z l'
  have k := rankModulo_pow_sup_deep (𝒜 := 𝒜) (Z := red (E.fst.zeros (G.y r) n) ⊔ red A) (Class.top _) (by sites) z l
  have s := E.var.exc_top_zeros E.fst (G.y r) n
  simp only [pow_top, exc, top_sup_eq, Acts.rk_window _ _ le_rfl z l, Acts.count_zero, zero_add, Indep.rk_sup (⟨_, y, by sites⟩ : Indep _ (red A))] at h i k s
  simp [Acts.count_eq, Spec.rk_eq, div_eq_mul_inv] at h i k s ⊢
  rw [i, ← s] at h; linarith

variable [Fintype γ] [G.Good] (fit : Fintype.card γ * ε < Nat.card κ)

theorem on_rel (r) : On E.sitesᶜ (red ((G.disc r).rel κ)) := red.on (lies_sub.1 (lies E.sites _))

include fit

theorem le_preimage_raise (r) (z : 0 ≤ a) : (E.res (G.ev μ r)).preimage (G.window κ μ 0 r) ≤
    (𝒜.res.raise μ μ a).preimage ((E.res (G.ev μ r)).preimage (G.window κ μ 0 r)) := fun x m => by
  choose u h using fun j => exists_value_raise (Z := LocalRingAtPrime (B.p j)) (C (Jet.var ..))
    (show IsCoprime (denom (G.π j) (G.y r j) (E.var.Q j / n)) X from isCoprime_one_left.add_mul_right_left _) (Nat.card μ * Q j) (E.var.Q j) (Q.len a j)
  simp only [Mesh.window, Acts.window, Lin.Map.mem_preimage, ← E.res_raise z, ← E.res_raise le_rfl, zero_add] at m ⊢
  have cut (i) : 𝒜.res.cut κ i = E.res fun j => ofOper (· %ₘ (X ^ Q.len i j : (LocalRingAtPrime (B.p j))[X])) :=
    Lin.Map.graph_injective (by rw [← E.red_op, ← E.cut_eq]; exact (𝒜.red_oper (.jet .zero _)).symm)
  have k := G.mulPoly_mem fit (by simp) le_rfl (u := u) (by simp) m
  rw [← sup_right_idem]; refine Lin.Sub.mem_sup.2 ⟨_, k, _, 𝒜.res.mem_deep.2 ?_, add_sub_cancel ..⟩
  simp only [map_sub, sub_eq_zero, cut, E.res_comp]; refine DFunLike.congr_fun (E.res_congr fun j F => funext fun l => ?_) x
  simp only [LinearMap.comp_apply, Mesh.ev, ev_apply, Plane.raise, cut_apply, ofOper_ofPoly (T := (X ^ Q.len 0 j * ·)) (.mulLeft _ (X ^ Q.len 0 j)) (by simp) (degree_moebius _),
    mulPoly_ofPoly (Nat.div_le_self ..), ofPoly_apply]
  refine ite_congr rfl (fun lt => congrArg _ ?_) fun _ => rfl
  simpa [Width.len, sub_eq_zero] using X_pow_dvd_iff.1 (h j F) l (by rwa [Width.len, ← Nat.cast_mul, Nat.floor_natCast] at lt)

theorem le_rank [Fintype ρ] {A : ρ → K.Sub Unit} (o : ∀ r, On E.allᶜ (A r)) (z : 0 ≤ a) (l : a ≤ Nat.card μ) (l' : a ≤ Nat.card κ) {k : ℕ} (many : Nat.card μ ≤ k * a) :
    (∑ r, 𝒜.res.count (red ((G.disc r).rel κ)) (Nat.card μ)) / n - G.rank μ (G.window κ μ 0) w univ ≤
      k * ((∑ r, (𝒜.res.count (red ((G.disc r).rel κ)) a + exc (red ((G.disc r).rel κ)) ((red (A r)).pow κ ⊔ 𝒜.res.deep κ a))) / n -
        a * exc (red (E.fst.polys w)) (univ.inf fun r => red (E.fst.zeros (G.y r) n) ⊔ red (A r))) := by
  let N := (red (E.fst.polys w)).pow μ; let Z (b r) := (E.res (G.ev μ r)).preimage (G.window κ μ 0 r) ⊔ 𝒜.res.deep μ b
  have d := E.disjoint
  have y : On 𝒜.sitesᶜ (red (E.fst.polys w)) := On.compl (red.on (E.fst.on_polys w)) d
  have y' (r) : On 𝒜.sitesᶜ (red (E.fst.zeros (G.y r) n) ⊔ red (A r)) :=
    Class.sup _ (On.compl (red.on (E.fst.on_zeros ..)) d) (On.mono (red.on (o r)) (by simp [Plane.all]))
  have ow (r) : On E.sitesᶜ (G.window κ μ 0 r) := on_window d (on_rel G r)
  have eq {b : ℝ} (z : 0 ≤ b) (l : b ≤ Nat.card μ) : coker N (Z b) = (∑ r, 𝒜.res.count (red ((G.disc r).rel κ)) b) / n - exc N (univ.inf (Z b)) := by
    rw [coker, sum_div]; congr 2 with r
    rw [excess_top_sup_eq_sub, excess_top_preimage_eq_div G r (ow r), rankModulo_deep_preimage_eq_div G r (ow r) z, ← sub_div, ← excess_top_sup_eq_sub, ← Acts.count, Mesh.window, Acts.count_window _ _ le_rfl z l le_rfl]; simp
  have layers (k : ℕ) : coker N (Z (k * a)) ≤ k * coker N (Z a) := by
    induction k with
    | zero => simp [coker, Z]
    | succ k ih =>
      have e := 𝒜.res.range_raise_sup (κ := μ) (κ' := μ) z (by simp) le_rfl
      rw [Acts.deep_eq_bot _ (by simpa), sup_bot_eq] at e
      have := coker_le_add (N := N) (f := 𝒜.res.raise μ μ a) (X := 𝒜.res.deep μ (k * a))
        (fun _ m => Lin.Map.mem_preimage.2 (𝒜.res.oper_mem (.mul (.X_pow (Q.short_len a))) (𝒜.stable_res y) m))
        (le_preimage_raise G fit · z) fun _ m => Lin.Map.mem_preimage.2 (𝒜.res.raise_mem_deep z (by positivity) m)
      rw [← Lin.Map.range, e, add_comm a] at this; grw [Nat.cast_succ, add_one_mul, add_one_mul, ← ih]; exact this
  have h := layers k
  rw [show Z (k * a) = Z (Nat.card μ) by simp only [Z, Acts.deep_eq_bot _ many, Acts.deep_eq_bot _ le_rfl], eq (by simp) le_rfl, eq z l] at h
  refine le_trans (by simp [Z, N, Mesh.rank, Acts.deep_eq_bot _ le_rfl]) (h.trans (mul_le_mul_of_nonneg_left ?_ k.cast_nonneg))
  have near (r) : exc (Z a r) ((red (E.fst.zeros (G.y r) n) ⊔ red (A r)).pow μ ⊔ 𝒜.res.deep μ a) ≤
      exc (red ((G.disc r).rel κ)) ((red (A r)).pow κ ⊔ 𝒜.res.deep κ a) / n := by
    have drop {ι : Type} [Finite ι] {X Y Z : K.Res.Sub ι} (l : Y ≤ Z) : exc (X ⊔ Y) Z = exc X Z := by rw [exc, exc, sup_assoc, sup_of_le_right l]
    have := red.on (o r); unfold Plane.all at this
    grw [drop le_sup_right, preimage_const G r (o r) z l l', G.excess_preimage_le_div r (ow r) (on_window d (by sites)), Mesh.window, Acts.window, Acts.window, excess_preimage_preimage_le,
      zero_add, zero_add, drop (le_sup_of_le_right (𝒜.res.deep_anti l))]
  have := (excess_mono₃ (le_refl N) (inf_pow_deep (𝒜 := 𝒜) (a := a) y')).trans (excess_triangle₄ _ (univ.inf (Z a)) _)
  grw [rankModulo_pow_sup_deep y (Class.finsetInf _ fun r _ => y' r) z l, excess_inf_inf_le_sum₂, sum_le_sum fun r _ => near r, ← sum_div] at this
  rw [sum_add_distrib, add_div]; linarith

end RankTwoForms.Congruence.Fibre.Lines.Thin
