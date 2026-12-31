import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.OptimalChain

noncomputable section

namespace FormsAsCovers.Summit.Products.First

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Finset Filter Topology Order.Ideal Products.Lat Products.Lat.Stage

variable {P ι : Type} [Divisors P] {d e m C k : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {K : Rounding F.first}
  {ν : Bool → ι → PolyFun (Deg H) →ₗ[ℝ] ℝ} {K' : Rounding F.second} {a b r θ Λ : ℚ≥0} {c : Fin m → ℝ} {B₀ T : Finset ℚ≥0} {W : Finset Point} {A ω : ℝ}

omit [NeZero d] in
theorem IsTrue.add {E : Stage F} {𝒟 : Family E} {g N} (h : IsTrue 𝒟 g N) (fine : 𝒟.IsFine) (t) : IsTrue 𝒟 (g + t) N := ⟨h.1.add fine t, fun s => (add_assoc g t s).symm ▸ h.2 _⟩

theorem IsCopy.isTrue {E E' : Stage F} {c : Lat.Copy E E'} {π g N R} (h : IsCopy K c π g N R) : IsTrue (K.family E) g N := ⟨h.1, h.2⟩

theorem principal_crown {E : Stage F} (π : ∀ n, Shifted (E.M n) 0) : (principal (part K π ⊔ K.rel E) : (K.on E).Part) = crown K π := principal_sup ..

private theorem ends_step {α : Type*} {r : α → α → Prop} {x y : α} {f : ℕ → α} {j} (l : j < k) (both : r x y) (each : ∀ j, 0 < j → j < k → r x (f j) ∧ r (f j) y)
    (next : r (f j) (f (j + 1))) : r (if j = 0 then x else if j < k then f j else y) (if j + 1 = 0 then x else if j + 1 < k then f (j + 1) else y) := by grind

theorem ray_le {g : Point} {x t : ℚ≥0} (h : x + k * t ≤ b) : g + x • ray + k • Dir.two.by t ≤ g + b • ray := by
  rw [add_assoc]; exact add_le_add le_rfl fun i => by cases i <;> simp [ray, h, le_self_add.trans h]

theorem exists_indices {ξ : ℕ → ℝ} {n : ℕ} {x : ℝ} (pos : 0 < n) (z : ∀ j < k * n, 0 ≤ ξ j) (h : ∑ j ∈ range (k * n), ξ j ≤ n * x) :
    ∃ i : ℕ → ℕ, i 0 = 0 ∧ i k = k * n ∧ (∀ j ≤ k, j * n ≤ i j ∧ i j ≤ j * n + n ∧ i j ≤ k * n) ∧ ∀ j, 0 < j → j < k → i j < k * n ∧ ξ (i j) ≤ x := by
  have le {j} (l : j < k) : j * n + n ≤ k * n := by nlinarith
  choose! i mem small using fun j (l : j < k) => exists_le_of_sum_le (f := ξ) (g := fun _ => x) (nonempty_Ico.2 (lt_add_of_pos_right (j * n) pos))
    ((sum_le_sum_of_subset_of_nonneg (fun i m => mem_range.2 ((mem_Ico.1 m).2.trans_le (le l))) fun i m _ => z i (mem_range.1 m)).trans (by simpa using h))
  simp only [mem_Ico] at mem
  refine ⟨fun j => if 0 < j ∧ j < k then i j else j * n, by simp, by simp, fun j l => ?_, fun j p l => ?_⟩ <;> dsimp only
  · split_ifs with h; exacts [⟨(mem j h.2).1, (mem j h.2).2.le, (mem j h.2).2.le.trans (le h.2)⟩, ⟨le_rfl, le_self_add, by gcongr⟩]
  · rw [ite_eq_left ⟨p, l⟩]; exact ⟨(mem j l).2.trans_le (le l), small j l⟩

section

variable {E₀ E E₁ E' : Stage F} {c₀ : Lat.Copy E₀ E} {c₁ : Lat.Copy E E₁} {L : Lift (θ • ray) m C ν E₁ E'} {D : ι → Deg H} {g : Point} {n : ℕ} {ω' γ x : ℝ}
  {N : ℕ → (K.on E).Sub} {R : ℕ → (K.on E').Sub} {ξ : ℕ → ℝ} {Δ : Deform F} [∀ E, Δ.Fits (K.family E)]

set_option maxHeartbeats 400000 in
theorem exists_coarse (lin : IsLinear K Δ) (total : k * ω = steep d - (steep d)⁻¹) (step : n * ω' = ω) (mono : Monotone N) (γp : 0 ≤ γ)
    (sum : ∑ j ∈ range (k * n), ξ j ≤ n * x) (has : (K.family E).Has g)
    (h : ∀ j < k * n, 0 ≤ ξ j ∧ IsCopy K (c₁.trans L.copy) (corner c₀) g (N j) (R j) ∧ (∀ t, Sits (g + t) (principal (N j)) (crown K (corner c₀))) ∧
      (ξ j ≤ x → Measured K L c₁ (corner c₀) D c W g T K' Λ (N j) (R j) γ))
    (ends : ∀ N ∈ [K.rel E, part K (corner c₀) ⊔ K.rel E], ∀ R, (∀ g, (K.family E).Has g → IsCopy K (c₁.trans L.copy) (corner c₀) g N R) →
      Measured K L c₁ (corner c₀) D c W g T K' Λ N R γ) :
    ∃ S : FirstSliceChain K ν D E₀ W (g + m • θ • ray) T k ω γ, (∀ j ≤ k, AreRound K ν D K' Λ W (g + m • θ • ray) T (S.Z · j) γ) ∧
      ∀ (Δ : Deform F) [∀ E, Δ.Fits (K.family E)], (∀ σ, ∀ j < k * n, ξ j ≤ x → ∀ t ∈ T,
      StaysAt Δ (g + m • θ • ray + Dir.two.by t) ((steep d)⁻¹ + j * ω') (crown K fun n => L.hom σ (c₁.hom (corner c₀ n)))
        (principal (L.sub K σ (R j)) ⊔ (K.family E').bot) γ) → S.Stay Δ := by
  have all : (k * n : ℕ) * ω' = _ := (by push_cast; rw [mul_assoc, step] : _ = k * ω).trans total
  have pos := (step_pos total).2
  have ωp := (step_pos all).1
  obtain ⟨i, zero, last, near, good⟩ := exists_indices (Nat.pos_of_mul_pos_left (step_pos all).2) (h · · |>.1) sum
  have up j (l : j < k) : i j ≤ i (j + 1) ∧ i (j + 1) ≤ i j + 2 * n := by constructor <;> linarith [near j l.le, near (j + 1) l]
  refine (exists_firsts (K' := K') (Λ := Λ) (E₀ := E₀) (L := L) (c₁ := c₁) (c := c) lin (ray_slow θ) (isLike_corner c₀).1 pos γp (u := fun j => (steep d)⁻¹ + i j * ω')
    (N := fun j => if j = 0 then K.rel E else if j < k then N (i j) else part K (corner c₀) ⊔ K.rel E)
    (R := fun j => if j = 0 then part K (corner (c₀.trans (c₁.trans L.copy))) ⊓ K.rel E' else if j < k then R (i j) else part K (corner (c₀.trans (c₁.trans L.copy))))
    (L.breadth_hom (c₀.trans c₁)) (fun j l => and_assoc.1 ⟨?_, le_add_of_nonneg_right (by positivity), (slope_mem all (near j l).2.2).2⟩)
    ⟨inf_le_right, by simp [zero]⟩ ⟨(ite_eq_right pos.ne').trans (ite_eq_right (lt_irrefl k)), by simp only [last, all, add_sub_cancel]⟩ fun j l => ⟨fun t => ?_, ?_⟩).imp
      fun S s => ⟨s.1, fun Δ _ k => s.2 Δ fun σ j p l => ?_⟩
  · split_ifs with u v
    · exact ⟨isCopy_bot _ _ has, ends _ (.head _) _ fun _ => isCopy_bot _ _⟩
    · obtain ⟨u, v⟩ := good j (by omega) v; exact ⟨(h _ u).2.1, (h _ u).2.2.2 v⟩
    · exact ⟨isCopy_top _ _ has, ends _ (.tail _ (.head _)) _ fun _ => isCopy_top _ _⟩
  · refine ends_step (r := fun A B : (K.on E).Sub => Sits (g + t) (principal A) (principal B)) (f := fun j => N (i j)) l ?_ (fun j p l => ?_)
      (.of_le (Order.Ideal.principal_le_iff.2 (Order.Ideal.mem_principal.2 (mono (up j l).1)))) <;> simp only [principal_crown]
    · exact .of_le (le_sup_right (a := principal (part K (corner c₀))) (b := (K.family E).bot))
    · obtain ⟨-, u, v, -⟩ := h _ (good j p l).1
      have base := (u.isModule.add (fine K E) t).bot (fine K E)
      rw [show (principal (K.rel E) : (K.on E).Part) = (K.family E).bot from rfl]; exact ⟨base, v t⟩
  · rw [add_sub_add_left_eq_sub, ← sub_mul, ← step, ← mul_assoc]
    exact ⟨mul_nonneg (sub_nonneg.2 (mod_cast (up j l).1)) ωp.le, mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.2 (mod_cast (up j l).2)) ωp.le⟩
  · rw [ite_eq_right p.ne', ite_eq_left l]; exact k σ _ (good j p l).1 (good j p l).2

end

set_option maxHeartbeats 1200000 in
theorem HasLifts.hasFirsts {c'} (lifts : HasLifts F θ m C c ν) (good : K.IsGood c') (high : K.ℓ < a) (measures : Measures C K ν θ c K' Λ e a W T b r B₀ A) (Ap : 0 ≤ A) (half : 2⁻¹ ≤ r)
    (big : ∀ b ∈ B₀, e + 2 ≤ b) (one : 1 ≤ b) (far : ∀ x ∈ T, 1 + d * x ≤ b) (C₀) : HasFirstSliceChains K ν K' Λ e C₀ a (b + m * θ) W T := by
  rw [HasFirstSliceChains, add_smul, mul_smul, Nat.cast_smul_eq_nsmul, ← add_assoc]
  intro k ω total γ γp
  obtain ⟨B, unit, steps, nodes, nonzero⟩ : ∃ B : Finset ℚ≥0, 1 ∈ B ∧ (∀ b ∈ B₀, ∀ j ≤ e + 1, b + (j : ℕ) * 1 ∈ B) ∧
      (∀ x ∈ insert 0 (T.image (· + 1)), ∀ i : Fin m, node θ (b + x) i ∈ B) ∧ ∀ b ∈ B, 0 < b :=
    ⟨insert 1 (image₂ (fun b (j : ℕ) => b + j * 1) B₀ (range (e + 2)) ∪ image₂ (fun x (i : Fin m) => node θ (b + x) i) (insert 0 (T.image (· + 1))) univ), mem_insert_self ..,
      fun _ i _ l => mem_insert_of_mem (mem_union_left _ (mem_image₂_of_mem i (mem_range_succ_iff.2 l))),
      fun _ i _ => mem_insert_of_mem (mem_union_right _ (mem_image₂_of_mem i (mem_univ _))), (forall_mem_insert ..).2 ⟨one_pos, forall_mem_union.2
        ⟨forall_mem_image₂.2 fun b i _ _ => lt_of_lt_of_le (by positivity) ((big b i).trans le_self_add), forall_mem_image₂.2 fun _ _ _ _ => by unfold node; positivity⟩⟩⟩
  obtain ⟨M, Mp, bound⟩ := ((eventually_gt_atTop (0 : ℝ)).and ((eventually_all_finset B).2 fun b _ => eventually_ge_atTop ((b : ℝ) ^ e))).exists
  have ωp := (step_pos total).1
  have Λp := steep_pos d
  let f (η ξ : ℝ) := A * (2 ^ (e + 1) * (((2⁻¹ + r) * ξ + η) * M))
  let last (η : ℝ) := (d + 1 : ℕ) * (f (steep d * η) η + (2 * m + ∑ i, |c i|) * M * η + (4 * (∑ i, |c i|) * M + 2) * η + steep d * (m * (2 * (η / ω * M)))) +
    steep d * f η (η / ω) + m * ((d + 1 : ℕ) * (η + steep d * (2 * (η / ω * M))))
  have small {f : ℝ → ℝ} {γ : ℝ} (p : 0 < γ) (c : Continuous f) (z : f 0 = 0) : ∀ᶠ η in 𝓝[>] 0, f η ≤ γ :=
    nhdsWithin_le_nhds ((c.tendsto' 0 0 z).eventually_le_const p)
  obtain ⟨η, (ηp : 0 < η), final, middle, outer⟩ := (eventually_mem_nhdsWithin.and ((small (f := last) γp (by fun_prop) (by simp [last, f])).and
    ((small (f := fun η => f η (η / ω)) γp (by fun_prop) (by simp [f])).and (small (f := fun η => f η (2 * η)) γp (by fun_prop) (by simp [f]))))).exists
  obtain ⟨b₀, b₁, q, p₀, between, ω₀, ω₀p, cone⟩ := exists_cone K e C₀ high nonzero unit half ηp
  have size b (i : b ∈ B) : (b₀ ≤ b ∧ b ≤ b₁) ∧ (b : ℝ) ^ e ∈ Set.Ioc 0 M := ⟨between b i, by positivity [nonzero b i], bound b i⟩
  obtain ⟨n, np, narrow⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat ω).eventually_le_const ω₀p)).exists
  have step : n * (ω / n) = ω := by field_simp
  have all : (k * n : ℕ) * (ω / n) = _ := (by push_cast; rw [mul_assoc, step] : _ = k * ω).trans total
  obtain ⟨τ, (τp : 0 < τ), few, tiny⟩ := (eventually_mem_nhdsWithin.and ((small (f := (q * ·)) ηp (by fun_prop) (by simp)).and
    ((small (f := (((k * n : ℕ) + 1) * ·)) (γ := η * b₀ ^ e) (by positivity) (by fun_prop) (by simp)).and
      (small (f := fun τ => ((k * n : ℕ) + 1) * (m * (q * τ))) ηp (by fun_prop) (by simp))))).exists
  filter_upwards [cone, (eventually_all_finset {0, 1}).2 fun s _ => eventually_whole K e C₀ (high.trans_le (le_self_add (b := s))) b₁ (show 0 < η * b₀ ^ e by positivity)]
    with δ cone hom E₀ isCone D kills 𝓢 Δ _ concave q' slice β βp
  choose thin x Z dens slices using fun E (c : Lat.Copy E₀ E) => cone isCone (isLike_corner c)
  obtain ⟨E, c₀, V, ⟨N, ξ, mono, up, zero, sum, each⟩, best⟩ := exists_optimal (K := K) (E₀ := E₀) (Δ := Δ) (g := apex a 1 + b₀ • ray) slice τp βp all
    (fun E I h u => by simpa only [whole_eq, φ_bot h.has, sub_eq_add_neg] using ((concave h).add (.const _)).add (.const _))
    (G := fun {E} c V => ∃ (N : ℕ → (K.on E).Sub) (ξ : ℕ → ℝ), Monotone V ∧ Monotone N ∧ V 0 = (K.family E).bot ∧ ω / n * ∑ j ∈ range (k * n), ξ j ≤ η ∧ ∀ j < k * n,
      V j ≤ crown K (corner c) ∧ 0 ≤ ξ j ∧ IsSlice e (K.family E) (apex a 1) B b₀ (Z E c) b₁ (crown K (corner c)) (V j) (N j) (ξ j))
    fun ψ E c τ p => (slices E c (Δ := Δ ψ) (isLinear K good _) all narrow τ p).imp fun V ⟨N, ξ, a, b, c, d, h⟩ => ⟨⟨N, ξ, a, b, c, d, (h · · |>.2)⟩, (h · · |>.1)⟩
  obtain ⟨E₁, c₁, prep, -⟩ := E.exists_prepared
  obtain ⟨E', ⟨L⟩⟩ := lifts.out E₁
  obtain ⟨_, -, -, ⟨ψ, -⟩, -⟩ := slice
  choose! R copy using fun j l => (each j l).2.2.exists_isCopy (each j l).1 (isLike_corner c₀).1 (prep.trans L.copy)
  have later j l {b} (h : 1 ≤ b) : IsCopy K _ _ (apex a 1 + b • ray) (N j) (R j) := add_ray (apex a 1) ((between 1 unit).1.trans h) ▸ (copy j l).add _
  have measure {N R ξ} (h : IsCopy K (c₁.trans L.copy) (corner c₀) (apex a 1 + b₀ • ray) N R) (low : IsTrue (K.family E) (apex a 2⁻¹ + b₀ • ray) N) (z : 0 ≤ ξ)
      (l : Level e K a b₁ B (corner c₀) N ξ) :
      Measured K L c₁ (corner c₀) D c W (apex a 1 + b • ray) T K' Λ N R (f η ξ) :=
    measures c₀ L (x E c₀) kills prep (by positivity) (add_ray (apex a 1) (between 1 unit).1 ▸ h.add _)
      (add_ray (apex a 2⁻¹) (between 1 unit).1 ▸ low.add (fine K E) _) fun s i t le b j =>
      (l.fault low.1 i (dens E c₀ s i t le) (by simpa using big b j) (steps b j) size (by positivity)).trans (by gcongr)
  have grow {u v} (l : u ≤ v) : f η u ≤ f η v := by unfold f; gcongr
  have measured j l := measure (copy j l) ((each j l).2.2.lower (by rw [add_right_comm, apex_slow, halves])) (each j l).2.1 (each j l).2.2.late
  have has := has_apex K E high one_pos (one_pos.trans_le one)
  refine (exists_coarse (L := L) (c₀ := c₀) (c₁ := c₁) (c := c) (x := η / ω) (isLinear K good (Δ ψ)) total step up γp.le
    (((le_div_iff₀' (by positivity)).2 sum).trans_eq (by field_simp)) has (fun j l => ⟨(each j l).2.1, later j l one, fun t => ?_,
      fun h => (measured j l).mono ((grow h).trans middle)⟩) fun N i R h => (measure (h _ (has_apex K E high one_pos p₀))
        (h _ (has_apex K E high (by norm_num) p₀)).isTrue (by positivity) fun s j b l => ?_).mono outer).imp
        fun S => And.imp_right fun stay => best.mono fun ψ ⟨old, opt⟩ => ⟨old, stay _ fun σ j l le t i => ?_⟩
  · rw [← add_ray _ ((between 1 unit).1.trans one), add_assoc]; exact ((each j l).2.2.sits _).mono le_rfl ((span_le _ _).trans (each j l).1)
  · obtain rfl | rfl := List.mem_pair.1 i
    · obtain ⟨_, hom⟩ := (hom s j isCone (isLike_corner c₀) (isLinear K good (Δ ψ))).2
      obtain ⟨u, v⟩ := between b l
      have x := le_of_abs_le (abs_div_sub_le p₀ u (hom _ ⟨p₀.trans_le u, v⟩))
      have y := neg_le_of_abs_le (abs_div_sub_le p₀ (u.trans v) (hom _ ⟨p₀.trans_le (u.trans v), le_rfl⟩))
      rw [apex_one, show (principal (K.rel E) : (K.on E).Part) = (K.family E).bot from rfl]; linarith only [x, y]
    · rw [principal_crown, excess_self₂, excess_self₂, zero_div, zero_div]; positivity
  choose! U copies using fun j l => exists_copies (c₁.trans L.copy) (opt.1 j l).1
  have carried j (l : j < k * n) : Carried e (apex a 1) B b₁ (Z E c₀) _ _ (V j) (U j) (N j) (R j) (ξ j) :=
    ⟨(each j l).2.2, (each j l).1, (each j l).2.1, copies j l, (copy j l).follows, (copy j l).inside⟩
  have mem : t + 1 ∈ insert 0 (T.image (· + 1)) := mem_insert_of_mem (mem_image_of_mem _ i)
  have eq : apex a 1 + b • ray + (t + 1) • ray = apex a 1 + (b + (t + 1)) • ray := by rw [add_assoc, ← add_smul]
  have on := lifts.staysAt (y := fun j => f η (ξ j)) (isLinear K good (Δ ψ)) L prep all opt mono zero p₀ carried (eq ▸ has.add _) (nodes _ mem) size
    ((mul_le_mul_of_nonneg_right narrow (excess_nonneg₃ ..)).trans (thin E c₀)) tiny (add_zero a ▸ (hom 0 (by simp) isCone (isLike_corner c₀) (isLinear K good (Δ ψ))).1)
    (fun j l => eq ▸ (measured j l).length _ mem) σ l
  have mem i : node θ b i ∈ B := add_zero b ▸ nodes 0 (mem_insert_self ..) i
  have off := L.firmAt_off (source_add _ _) (isLinear K good (Δ ψ)) (ray_slow θ) (fun _ => has.add _) (has.add _) (source_node _ θ b) mem (fun i => (size _ (mem i)).1.1)
    (fun i => (size _ (mem i)).2) (carried j l) ((opt.copy (prep.trans L.copy) copies).isLowInEveryCopy_of_lt l) (slope_mem all l.le) (x := Dir.two.by t) rfl
    (fun _ => ray_le ((add_le_add (between 1 unit).1 le_rfl).trans ((far t i).trans le_self_add))) σ
  refine ((measured j l).staysAt (later j l one) (isLike_corner c₀).1 i (slope_mem all l.le) (eq ▸ on) off).mono (le_trans ?_ final)
  have mean : ω / n * ∑ j ∈ range (k * n), f η (ξ j) ≤ f (steep d * η) η := calc
    _ = f ((k * n : ℕ) * (ω / n) * η) (ω / n * ∑ j ∈ range (k * n), ξ j) := by
      simp only [f, ← mul_sum, ← sum_mul, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ _ := by unfold f; gcongr _ * (_ * ((_ * ?_ + ?_ * _) * _)); exact all.trans_le (sub_le_self _ (by positivity))
  unfold last; grw [mean, sum, grow le, le, few]

end FormsAsCovers.Summit.Products.First
