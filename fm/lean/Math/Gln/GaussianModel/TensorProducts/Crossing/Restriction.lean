import Gln.GaussianModel.TensorProducts.Crossing.SparseTest

namespace GaussianTensorProducts.Cross
open Grand Grand.Limit Finset Theory _root_.GaussianTensorProducts.Cycle Real Site

variable {I P ι : Type} {r : I → ℕ} [Fintype I] [Setting I r P] {R B B' α β δ : ι → ℝ} {𝒯 : Theory R P} {Z ϑ W u x E x' E' : ι → P → ℝ} {m : ℕ} {w w' θ : ι → P → ℂ}
  {c : ι → P → Chain (m + 1)} {F : ι → GL (Fin (m + 1)) 𝔸 → ℂ} {ℓ j : ι → ℕ} {σ : Site 𝒯 Z ϑ}

theorem exists_split {A : ι → Type} [∀ i, Fintype (A i)] {V} (b : Bounded R fun i => (Fintype.card (A i) : ℝ)) (h : (𝒯.comp (Sigma.fst (β := A))).Slim V) (k : 𝒯.Slim u) :
    ∃ v, (𝒯.comp Sigma.fst).Slim v ∧ ∀ i, ∀ p ∈ 𝒯.good i, ∀ a, (v ⟨i, a⟩ p ≠ 0 → 0 < u i p ∧ 0 < V ⟨i, a⟩ p) ∧ (u i p ≤ V ⟨i, a⟩ p → ∑ a, v ⟨i, a⟩ p = u i p) := by
  let s (x : ι × ℕ) : Finset (A x.1) := {a | Fintype.equivFin _ a < x.2}
  let f (x : Σ i, A i) : ι × ℕ := (x.1, Fintype.equivFin _ x.2)
  have g := Slim.sum_finset (𝒯 := 𝒯.comp Prod.fst) (s := s) (U := fun x a => V ⟨x.1, a⟩) ((b.comp _).of_nonneg (by simp) fun _ => mod_cast card_le_univ _)
    (h.comp fun x : Σ x, s x => ⟨x.1.1, x.2⟩)
  refine ⟨_, ((k.comp Sigma.fst).min (h.add (g.comp f))).sub ((k.comp Sigma.fst).min (g.comp f)) fun a p o => min_le_min le_rfl (le_add_of_nonneg_left (h.3 a p o)),
    fun i p o a => ⟨fun z => ?_, fun l => ?_⟩⟩
  · have x := h.3 ⟨i, a⟩ p o; have y := g.3 (f ⟨i, a⟩) p o
    dsimp only at z y; generalize ∑ _ ∈ s _, (_ : ℝ) = t at z y; clear * - x y z; grind
  have := sum_range_sub (fun k => min (u i p) (∑ a ∈ s (i, k), V ⟨i, a⟩ p)) (Fintype.card (A i))
  rw [sum_range, ← (Fintype.equivFin _).sum_comp] at this
  refine (sum_congr rfl fun a _ => ?_).trans (this.trans (by simpa [s, k.3 i p o] using l.trans (single_le_sum (fun a _ => h.3 ⟨i, a⟩ p o) (mem_univ a))))
  rw [show s (i, Fintype.equivFin _ a + 1) = cons a (s (i, Fintype.equivFin _ a)) (by simp [s]) by ext; simp [s, le_iff_eq_or_lt, Fin.val_inj], sum_cons]

theorem Site.Small.eqv_label (h : σ.Small W) (a : 𝒯.Label ϑ w) (b : 𝒯.Label ϑ w') (d : Negligible R δ) (l : ∀ i, ∀ p ∈ σ.S i, ‖w i p - w' i p‖ ≤ δ i) :
    σ.Eqv W (fun i => lab (w i)) fun i => lab (w' i) := by
  have f := Null.faint (𝒯 := 𝒯) (w := fun i => (σ.S i).indicator fun p => w i p - w' i p) ⟨_, d.abs, fun i p _ => by
    by_cases o : p ∈ σ.S i; simpa [o] using (l i p o).trans (le_abs_self _); simp [o]⟩
  refine h.eqv a b ((((σ.lives.mul (.of_tame (S := fun i => (σ.S i)ᶜ) ((a.tame.sub b.tame).sub (.mul (.cut σ.isCuttingDivisor_theta) f.tame)) fun i p _ o s => ?_)).null fun _ _ _ o => o.2 o.1).add
    (f.mul_left σ.test.tame)).congr fun i => ?_)
  · simp [not_not.1 o, mul_sub]
  linear_combination σ.Y i * (lab (w i) - lab (w' i) - lab ((σ.S i).indicator fun p => w i p - w' i p)) * cut_mul_self (ϑ i)

theorem restrict (hW : σ.Small W) (hu : 𝒯.Slim u) (ends : 𝒯.Ends c B α x E) (w : 𝒯.Weighs c B' β x' E' F) (apart : Apart 𝒯 c Z ℓ j α β)
    (k : 𝒯.IsTest ϑ fun i => test (m + 1) (fun p => weight (F i) (c i p)) (x' i) (E' i)) (L : ∀ i, Frames (m + 1) (ℓ i) (j i)) (b : Bounded R fun i => (ℓ i : ℝ) ^ (j i + 1))
    (hθ : 𝒯.Label ϑ θ) (d : Negligible R δ) (deep : ∀ i, ∀ p ∈ σ.S i, 0 < u i p → W i p = Z i p ∧ u i p + 2 * Z i p ≤ E i p)
    (tube : ∀ i, ∀ p ∈ σ.S i, ∃ s, |s - α i| ≤ 1 / 4 ∧ Reaches (B i) (c i p) s ∧
      ∀ g k, At (c i p) (Chain.join g k) → position (Chain.join g k) = s → ‖(L i).op (F i) (Chain.join g k) - θ i p‖ ≤ δ i) :
    σ.Eqv W (fun i => dv (u i) * test (m + 1) (fun p => weight (F i) (c i p)) (x' i) (E' i)) fun i => dv (u i) * (lab (θ i) * (dv (x i) - dv (E i)) ^ m) := by
  obtain ⟨A, s, U, card, ⟨C⟩, cover⟩ := exists_charts ends σ.full b fun i => one_le_pow₀ (mod_cast (L i).prime.one_le)
  simp only [← Fintype.card_coe] at card
  have g := C.slim.1.sub ((σ.comp Sigma.fst).fibre.1.const_mul (.const 2))
  obtain ⟨v, hv, split⟩ := exists_split card (.posPart g ((σ.comp _).vertical g)) hu
  have k' := hθ.isTest.mul (((IsTest.dv σ.isCuttingDivisor_theta ends.isCut.good).sub (.dv σ.isCuttingDivisor_theta ends.slim.1)).pow m)
  refine ⟨.mul (.dv σ.isCuttingDivisor_theta hu.1) k, .mul (.dv σ.isCuttingDivisor_theta hu.1) k', fun {T} y => ?_⟩
  have all := (k.sub k').mul y
  let σ' := (σ.comp Sigma.fst).mul (.dv (σ.comp _).isCuttingDivisor_theta hv.1) (((σ.comp _).dv hv.1).mul_left (.cut (σ.comp _).isCuttingDivisor_theta))
  have key {a p} (o : p ∈ σ'.S a) : Z a.1 p < U a p ∧ W a.1 p = Z a.1 p :=
    have h := (split a.1 p (σ.good o.1) a.2).1 o.2
    ⟨by linarith [(lt_max_iff.1 h.2).resolve_right (lt_irrefl _), σ.fibre.3 a.1 p (σ.good o.1)], (deep _ p o.1 h.1).1⟩
  have le : σ'.IsBigOOnSet (ϑ ·.1) fun a p => min (ϑ a.1 p) (U a p) := .of_le fun a p o => (abs_of_pos (σ'.pos o)).trans_le (le_min le_rfl ((σ'.le a p (σ'.good o)).trans (key o).1.le))
  have small : σ'.Small (W ·.1) := let ⟨g, _, b, l⟩ := hW.comp Sigma.fst; ⟨g, _, b, fun a => ⟨(l a).1, fun p o => (l a).2 p o.1⟩⟩
  replace small := small.of_le σ'.fibre.1 fun a p o => by rw [(key o).2]
  have here {a p} (o : p ∈ σ'.S a) : x a.1 p - E a.1 p = begins (c a.1 p) (C.frame a p) ∧ ‖(L a.1).op (F a.1) (C.frame a p) - θ a.1 p‖ ≤ δ a.1 := by
    have z := (σ'.fibre.3 a p (σ'.good o)).trans_lt (key o).1
    have h := (C.during a p (σ'.good o) z).1
    obtain ⟨⟨t, l, r, e⟩, q, pos⟩ := And.intro (tube _ p o.1) (C.isCut.sharp.pos a p (σ'.good o))
    obtain rfl := eq_of_dwell (h.dwell_pos pos).ne' r.dwell_pos.ne' (by have := C.near a p (σ'.good o) z; clear * - this l; grind)
    obtain ⟨u, v⟩ := ends.eq _ p (σ'.good o) _ (by linarith) r
    exact ⟨by rw [u, v, h.finish_join pos, h.dwell_eq pos, add_sub_cancel_right], e _ _ h rfl⟩
  have run : Runs (σ'.lower (σ'.isCuttingDivisor_theta.min C.slim) (fun _ _ _ => min_le_left ..) le) C _ _ _ _ := ⟨apart.comp Sigma.fst, b.comp _, fun _ => le_rfl, fun _ _ _ => min_le_right ..,
    ⟨small.1, small.2.trans le⟩, (ends.isCut.good.sub ends.slim.1).comp _, fun o => (key o).1, fun o => (here o).1⟩
  have low {X} (h : 𝒯.IsTest ϑ X) := lower_test (h.comp Sigma.fst) (σ'.isCuttingDivisor_theta.min C.slim) fun _ _ _ => min_le_left ..
  have one := ((run.eqv (L ·.1) (weighs_comp w _) (low k)).trans ((run.small.eqv_label (run.label_op (L ·.1) (weighs_comp w _)) (low hθ) (d.comp _) fun _ _ o => (here o).2).mul
    (run.small.refl (.pow (.dv (low k).slim run.good) m)))).val (low y)
  simp only [divisor_sub₂] at one
  have total := hW.total card (((one.of_lower (all.comp _)).left (hW.1.comp _) fun _ _ o => (key o).2).of_mul (hW.comp _))
  have same := σ.cong σ.lives (.sum_finset (s := fun _ => univ) (u := fun i a => v ⟨i, a⟩) card (hv.1.comp fun a : Σ i, (univ : Finset (s i)) => ⟨a.1, a.2⟩)) hu.1 fun i p m o => by
    obtain ⟨t, l, r, -⟩ := tube i p o
    obtain ⟨a, l⟩ := cover i p m t l r
    exact (split i p m a).2 (le_max_iff.2 ((lt_or_ge ..).imp_left fun z => by linarith [(deep i p o z).2]))
  simp only [sum_const_zero] at total
  exact total.replace (((hW.eqv (.dv σ.isCuttingDivisor_theta (.sum_finset (s := fun _ => univ) (u := fun i a => v ⟨i, a⟩) card (hv.1.comp fun a : Σ i, (univ : Finset (s i)) => ⟨a.1, a.2⟩)))
    (.dv σ.isCuttingDivisor_theta hu.1) same.null).val all).congr (fun i => by rw [← mul_sum, ← divisor_sum]; ring) fun _ => rfl)

theorem restrict_zero (hW : σ.Small W) (l : 𝒯.Label E w) (l' : 𝒯.Label E' w') (g : 𝒯.Good x) (g' : 𝒯.Good x') (le : ∀ i, ∀ p ∈ 𝒯.good i, ϑ i p ≤ E i p)
    (k : 𝒯.IsTest ϑ fun i => test (m + 1) (w' i) (x' i) (E' i)) (e : ∀ i, ∀ p ∈ σ.S i, w' i p = w i p ∧ x' i p = x i p ∧ E' i p = E i p) :
    σ.Eqv W (fun i => test (m + 1) (w' i) (x' i) (E' i)) fun i => lab (fun p => (m + 1) * w i p) * dv (x i) ^ m := by
  have t := IsTest.dv σ.isCuttingDivisor_theta g
  have h := test_rest t (t.sub (.dv σ.isCuttingDivisor_theta l.slim.1)) (m + 1)
  refine hW.eqv k (.mul (Label.mul (.const σ.isCuttingDivisor_theta (.const _)) (lower_test l σ.isCuttingDivisor_theta le)) (t.pow m)) ?_
  have a := l'.test_congr l g' g (σ.vertical (g'.sub g)) σ.lives (fun i p _ o => .inr (e i p o)) (m + 1)
  have b := (exchange_label l l.slim fun _ _ _ => le_rfl).mul (σ.test.mul h).tame
  refine (a.sub b).congr_good (fun i => by have := k.step i; have := σ.test.step i; tame) fun i p o s => ?_
  have := congrFun₂ (theta_add_rest (dv (x i)) (dv (x i) - dv (E i)) m) p s
  rw [label_mul₃, label_const₂, map_add, map_natCast, map_one]
  generalize test (m + 1) (w' i) (x' i) (E' i) = X
  simp only [test, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, cut_apply] at this ⊢
  by_cases z : s < ϑ i p
  · simp only [z, z.trans_le (le i p o), ↓reduceIte]; linear_combination -σ.Y i p s * lab (w i) p s * this
  simp only [z, ↓reduceIte, zero_mul, mul_zero, sub_zero]

theorem theta_mul (hW : σ.Small W) (ends : 𝒯.Ends c B α x E) (le : ∀ i, ∀ p ∈ 𝒯.good i, ϑ i p ≤ E i p) (sub : ∀ i, σ.S i ⊆ tube (c i) (B i) (α i)) {X : ι → Loc P}
    (e : X = (fun i => dv (x i)) ∨ X = fun i => dv (x i) - dv (E i)) :
    σ.Eqv W (fun i => theta (dv (x i)) (dv (x i) - dv (E i)) (m + 1) * X i ^ m) fun i => (dv (x i) * (dv (x i) - dv (E i))) ^ m := by
  have a := IsTest.dv σ.isCuttingDivisor_theta ends.isCut.good
  have b := a.sub (.dv σ.isCuttingDivisor_theta ends.slim.1)
  have l := (σ.lives.mono fun i _ _ o => sub i o).mul_right (tame_theta (.dv ends.isCut.good) (.sub (.dv ends.isCut.good) (.dv ends.slim.1)) m)
  have drop {X} (t : 𝒯.IsTest ϑ X) (h : 𝒯.Null fun i => cut (ϑ i) * σ.Y i * theta (dv (x i)) (dv (x i) - dv (E i)) m * cut (E i) * X i) :=
    h.congr_good (fun i => (l.tame.step i).mul (t.step i)) fun i p o s => by
      by_cases z : s < ϑ i p; simp [cut_apply, z.trans_le (le i p o)]; simp [cut_apply, z]
  obtain rfl | rfl := e
  · exact hW.eqv ((test_theta a b _).mul (a.pow m)) ((a.mul b).pow m) ((drop (a.pow _) (ends.null_stop l)).congr fun _ => by rw [theta_mul_left, mul_pow]; ring)
  exact hW.eqv ((test_theta a b _).mul (b.pow m)) ((a.mul b).pow m) ((drop (b.pow _) (ends.null_start l)).congr fun _ => by rw [theta_mul_right, mul_pow]; ring)

end GaussianTensorProducts.Cross
