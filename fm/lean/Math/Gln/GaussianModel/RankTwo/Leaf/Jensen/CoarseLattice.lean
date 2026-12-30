import Gln.GaussianModel.RankTwo.Leaf.Jensen.FactorReplacement
import Gln.GaussianModel.RankTwo.Leaf.Heights.DirectImageRank

noncomputable section
namespace RankTwoForms.Leaf.Jensen
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology ValuedField Finset
open GaussianFoundations.Motives (Qbar)
open Angle (spot mesh index)

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓕 : Functions 𝒜} {U : Set Site} {e s δ ζ ξ η : ℝ}

def piece {d : ℕ} [NeZero d] (S : Angle → F.Sub Unit) (a : ZMod d) : F.Sub Unit := (univ.erase a).inf fun i => S (spot d i.val)

theorem rk_pieces {d : ℕ} [NeZero d] {S : Angle → F.Sub Unit} (h : ∀ θ, exc ⊤ (S θ) ≤ e) (l : rk (univ.inf fun i : ZMod d => S (spot d i.val)) ≤ δ)
    (u : Finset (ZMod d)) : #u * (1 - (d - 1) * e - δ) ≤ rk (u.sup (piece S)) := by
  induction u using Finset.cons_induction with
  | empty => simp
  | cons a u n ih =>
    have x : exc ⊤ (piece S a) ≤ (d - 1) * e := (excess_finsetInf_le_sum₅ ..).trans ((sum_le_sum fun _ _ => h _).trans (by simp [NeZero.pos]))
    have y : rk (piece S a ⊓ u.sup (piece S)) ≤ δ := l.trans' <| rk_mono <| Finset.le_inf fun i _ => by
      obtain rfl | k := eq_or_ne i a
      exacts [inf_le_of_right_le (Finset.sup_le fun b m => inf_le (by grind)), inf_le_of_left_le (inf_le (by simpa))]
    have := rk_sup_add_inf (piece S a) (u.sup (piece S))
    rw [card_cons, sup_cons]; simp [exc] at x ⊢; linarith

def Splits (U : Set Site) (S A : Angle → K.Sub Unit) (s η : ℝ) (R : K.Mod Unit) : Prop := ∀ (f : K.Mod Unit → ℝ) (μ : Weight Angle) [μ.IsMean]
  (g : Angle → ℝ) C, (∀ θ, g θ ∈ Set.Icc 0 C) → (∀ Q Q', Lies Uᶜ Q → Lies Uᶜ Q' → f (Q ⊔ Q') ≤ f Q + f Q') →
    (∀ Q φ, Lies Uᶜ Q → f Q ≤ μ fun θ => exc (span Q) (S θ) * (g θ + C * dist (A φ) (A θ))) → f R ≤ s * (μ g + η * C)

open Classical in
theorem splits {d m : ℕ} [NeZero d] {S A : Angle → K.Sub Unit} {X : K.Mod Unit} (m0 : 0 < m) (on : ∀ θ, On Uᶜ (S θ)) (lies : Lies Uᶜ X)
    (r : ∀ θ, exc ⊤ (S θ) ≤ e) (x : rk (span X) ≤ ξ) (near : ∀ θ φ, ‖φ‖ ≤ 3 * mesh d + mesh m → dist (A (θ + φ)) (A θ) ≤ ζ)
    (between : ∀ θ, exc ((around d θ).inf fun i => S (spot d i)) (S θ) ≤ δ)
    (few : ∀ θ, #{j ∈ range d | ∃ φ, ‖φ‖ ≤ 3 * mesh d ∧ index m (θ + spot d (j : ℕ) + φ) ≠ index m (θ + spot d j)} ≤ d * (ζ / m))
    (se : s ≤ e) (small : (1 + ζ) * e * (1 + ζ) + 2 * m * δ + 2 * ξ ≤ s * (1 + η)) :
    Splits U S A s η ((univ.sup fun a : ZMod d => lat (piece S a)) ⊔ X) := fun f μ _ g C mem add bound => by
  have d0 := NeZero.pos d
  have δ0 := (exc_nonneg ..).trans (between 0)
  have e0 := (exc_nonneg ..).trans (r 0)
  have C0 := (mem 0).1.trans (mem 0).2
  have ζ0 := dist_nonneg.trans (near 0 0 (by simp; linarith [Angle.mesh_pos d, Angle.mesh_pos m]))
  have := Bdd.of_mem mem
  have crude {Y θ δ} (φ) (l : exc Y (S θ) ≤ δ) : exc Y (S θ) * (g θ + C * dist (A φ) (A θ)) ≤ δ * (C + C * 1) := by
    have := (exc_nonneg ..).trans l; have ⟨_, _⟩ := mem θ
    gcongr; rw [dist_eq_rk]; exact (sub_le_self _ (rk_nonneg _)).trans (by simpa using rk_mono (le_top (a := A φ ⊔ A θ)))
  let R (j b : ℕ) := ({a | index m (spot d (ZMod.val a) + spot d j) = b} : Finset (ZMod d)).sup fun a => lat (piece S a)
  have l (a : ZMod d) : Lies Uᶜ (lat (piece S a)) := lies_lat.2 (Class.finsetInf _ fun _ _ => on _)
  have l' (j b) : Lies Uᶜ (R j b) := Class.finsetSup _ fun _ _ => l _
  have cover (j) : f (univ.sup fun a : ZMod d => lat (piece S a)) ≤ ∑ b ∈ range m, f (R j b) := by
    rw [show univ.sup _ = (range m).sup (R j) from le_antisymm (Finset.sup_le fun a k =>
      le_sup_of_le (mem_range.2 (Angle.index_lt m0 _)) (le_sup_of_le (mem_filter.2 ⟨k, rfl⟩) le_rfl)) (Finset.sup_le fun _ _ => sup_mono (subset_univ _))]
    induction range m using Finset.cons_induction with
    | empty => simpa [exc] using bound ⊥ 0 (by sites)
    | cons b u _ ih => grw [sup_cons, sum_cons, add _ _ (l' ..) (Class.finsetSup _ fun _ _ => l' ..), ih]
  let t (θ) (j b : ℕ) := exc (span (R j b)) (S θ) * (g θ + C * dist (A (spot m b - spot d j)) (A θ))
  have term (θ) (j b : ℕ) : t θ j b ≤ (if ∃ φ, ‖φ‖ ≤ 3 * mesh d ∧ index m (θ + spot d j + φ) = b then 1 else 0) * (e * (g θ + C * ζ)) + δ * (C + C * 1) := by
    have := (mem θ).1
    split_ifs with h
    · obtain ⟨φ, k, rfl⟩ := h
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [one_mul]; unfold t; gcongr; exact (excess_mono₃ le_top le_rfl).trans (r θ)
      exact (near θ _ (norm_sub_le_of_le k (Angle.norm_sub_spot m0 (θ + spot d j + φ)))).trans_eq' (by congr 2; abel)
    rw [zero_mul, zero_add]; refine crude _ ((between θ).trans' (excess_mono₃ ?_ le_rfl))
    simp only [R, Hom.map_finsetSup, span_lat]
    refine Finset.sup_le fun a k => Finset.le_inf fun i o => ?_
    obtain ⟨lt, o⟩ := mem_around.1 o
    refine inf_le_of_le (b := (i : ZMod d)) (mem_erase.2 ⟨fun e => h ⟨spot d i - θ, by rwa [norm_sub_rev], ?_⟩, mem_univ _⟩) (by rw [ZMod.val_cast_of_lt lt])
    rw [← (mem_filter.1 k).2, ← e, ZMod.val_cast_of_lt lt]; congr 1; abel
  have sum (θ) : ∑ j ∈ range d, ∑ b ∈ range m, t θ j b ≤ d * ((1 + ζ) * (e * (g θ + C * ζ)) + m * (δ * (C + C * 1))) := by
    have := (mem θ).1
    have count (ψ) : ∑ b ∈ range m, (if ∃ φ, ‖φ‖ ≤ 3 * mesh d ∧ index m (ψ + φ) = b then 1 else 0 : ℝ) ≤
        1 + m * if ∃ φ, ‖φ‖ ≤ 3 * mesh d ∧ index m (ψ + φ) ≠ index m ψ then 1 else 0 := by
      rw [sum_boole]; split_ifs with h
      · grw [card_filter_le]; simp
      · rw [mul_zero, add_zero, Nat.cast_le_one, card_le_one]; grind only [mem_filter]
    grw [sum_le_sum fun j _ => sum_le_sum fun b _ => term θ j b]
    simp only [sum_add_distrib, ← sum_mul]
    grw [sum_le_sum fun j _ => count _, sum_add_distrib, ← mul_sum, sum_boole, few]
    simp; field_simp; rfl
  replace cover := (sum_le_sum (s := range d) fun j _ => (cover j).trans (sum_le_sum fun b _ => bound _ (spot m b - spot d j) (l' ..))).trans
    ((μ.mono sum).trans_eq' (by simp only [μ.map_sum, t]))
  have rest := (bound X 0 lies).trans (μ.le_const fun θ => crude 0 ((excess_le_rk₂ ..).trans x))
  replace cover : f (univ.sup fun a : ZMod d => lat (piece S a)) ≤ (1 + ζ) * e * (μ g + C * ζ) + 2 * m * δ * C := by simp [d0] at cover; linarith
  have : s ≤ (1 + ζ) * e := se.trans (le_mul_of_one_le_left e0 (by linarith))
  grw [add _ _ (Class.finsetSup _ fun _ _ => l _) lies]
  nlinarith only [cover, rest, this, small, C0, (μ.mem_Icc mem).2]

theorem exists_coarse [LabelClaim] [Complete F] [IsRich F] (V : Place 𝓕 K) {A : Pt → F.Sub Unit} (f : 𝓕.Fn A) (p : 0 < η) (u : U.Countable) :
    ∃ (S : Pt → F.Sub Unit) (T : Set Site), 𝓕.Fn S ∧ 0 < corank S ∧ T.Countable ∧ Disjoint U T ∧ (∀ z, On T (S z)) ∧ ∀ w t, ∀ᶠ D in atTop, ∀ᶠ x in V.gauss w t,
      ∀ U : Set Site, U.Countable → Disjoint U T → ∃ R ∈ Set.Icc (ball D) (ball 0), Lies Uᶜ R ∧
        Splits U (fun θ => V.emb (S (θ, x))) (fun θ => V.emb (A (θ, x))) (corank S) η R := by
  obtain ⟨ζ, ζ0, lt⟩ : ∃ ζ > (0 : ℝ), (1 + ζ) ^ 2 < 1 + η := (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)).exists_gt
  obtain ⟨ρ, ρ0, near⟩ := 𝓕.continuous f.choose_spec ζ ζ0
  obtain ⟨m, m0, le⟩ := ((eventually_gt_atTop 0).and (Angle.tendsto_mesh.eventually_lt_const ρ0)).exists
  obtain ⟨n, n0, le, few⟩ := ((eventually_gt_atTop 0).and ((((Angle.tendsto_mesh.const_mul 3).add_const (mesh m)).eventually_le_const (u := ρ) (by simpa)).and
    (Angle.eventually_interior m 3 (η := ζ / m) (by positivity)))).exists
  have := NeZero.of_pos n0
  obtain ⟨δ, δ0, pos, small⟩ : ∃ δ > (0 : ℝ), δ < 1 / n ∧ (1 + ζ) * (1 / n + δ) * (1 + ζ) + 2 * m * δ + 2 * ((n ^ 2 + 1) * δ) < (1 / n - δ) * (1 + η) :=
    ((eventually_lt_nhds (by positivity)).and (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp; field_simp; linarith))).exists_gt
  obtain ⟨S, h, T, c, d, on⟩ := exists_label 𝓕 n0 δ0 u
  have s := abs_le.1 h.corank_near
  refine ⟨S, T, h.fn, by linarith, c, d, on, fun w t => ?_⟩
  have fn : 𝓕.Fn fun z => Lin.Sub.pi (piece (d := n) fun θ => S (z + (θ, 0))) := .pi fun _ => .finsetInf fun _ => h.fn.add _
  filter_upwards [V.tight_test fn (.sumFst _) w t δ0, eventually_gt_atTop 0] with D tight D0
  filter_upwards [eventually_comap.1 tight, V.gauss_le_cofinite w t (eventually_generic.1 (near.and (h.rk_near.and (h.exhausts.and h.between))))] with x tight h U u d
  obtain ⟨near, r, exhausts, between⟩ := by simpa only [Set.mem_ofPred_eq, forall_and] using h
  replace on (θ) : On Uᶜ (V.emb (S (θ, x))) := V.emb.on (On.compl (on _) d)
  replace r (θ) : exc ⊤ (V.emb (S (θ, x))) ≤ 1 / n + δ := by have := (abs_le.1 (r θ)).2; simp [exc] at this ⊢; linarith
  let R := univ.sup fun a : ZMod n => lat (piece (fun θ => V.emb (S (θ, x))) a)
  have l : Lies Uᶜ R := Class.finsetSup _ fun _ _ => lies_lat.2 (Class.finsetInf _ fun _ _ => on _)
  obtain ⟨X, o, sup, rank⟩ := exists_subspace (M := ball D) (N := R) (by simp) u (by sites)
  refine ⟨_, ⟨sup, sup_le (by simp [R]) (inf_le_of_left_le (by gcongr))⟩, by sites, splits (δ := δ) (ξ := (n ^ 2 + 1) * δ) m0 on (by sites) r ?_
    (fun θ φ l => (near θ φ (l.trans le)).trans_eq' (by simp)) (fun θ => ?_) few (by linarith) (small.le.trans (by gcongr; linarith))⟩
  · have a := rk_pieces (d := n) r ((exhausts 0).trans' ((rk_mono (Finset.le_inf fun (i : ℕ) _ => inf_le_of_le (mem_univ ↑i)
      (by simp [arc, Angle.spot_mod, -ZMod.natCast_val]))).trans_eq ((congrArg rk (V.emb.map_finsetInf ..).symm).trans (V.emb.rk_eq _)))) univ
    have b := (tight (0, x) rfl).trans (add_le_add_left ((test_eq_rkMod ..).trans_le (rkMod_le_rk_lead _ D0)) _)
    simp only [Lax.map_pi, lat_pi, map_sumFst_pi] at b
    rw [← V.emb.rk_eq] at b
    simp only [Hom.map_finsetSup, show ∀ a : ZMod n, V.emb (piece (fun θ => S ((0, x) + (θ, 0))) a) = piece (fun θ => V.emb (S (θ, x))) a by simp [piece]] at b
    rw [show (#(univ : Finset (ZMod n)) : ℝ) * _ = 1 - n ^ 2 * δ by simp; field_simp; ring] at a
    grw [inf_le_right, span_sub, rank]; simp; linarith
  · simpa [arc] using (V.emb.excess_hom_eq ..).trans_le (between 0 θ)

end RankTwoForms.Leaf.Jensen
