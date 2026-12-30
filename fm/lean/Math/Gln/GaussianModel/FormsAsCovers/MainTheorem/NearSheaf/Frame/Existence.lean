import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Frame.PolytopeVolumeRatio

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Near.Top

open Grand Grand.Limit Filter Topology Main Fibres
open Real (exp exp_pos)

section

variable {P ι : Type} [Divisors P] {d n₀ : ℕ} {X : Summit.Model P d} {u v : ι → P → ℝ} {H : (convex P).Convex}

variable (X n₀ u) in
def IsShape (k : ℕ) : Prop := ∃ (κ : Type) (_ : Finite κ) (_ : Nonempty κ) (_ : Nat.card κ = k) (v : ι → κ → X.E n₀), ∀ n p, IsGreatest (.range fun j => X.val n₀ p (v n j)) (u n p)

theorem IsShape.add {k l} : IsShape n₀ X u k → IsShape n₀ X v l → IsShape n₀ X (fun n => u n + v n) (k * l)
  | ⟨κ, _, _, e, a, h⟩, ⟨μ, _, _, f, b, k⟩ => ⟨κ × μ, inferInstance, inferInstance, by rw [Nat.card_prod, e, f], fun n j => a n j.1 + b n j.2, fun n p =>
    ⟨let ⟨i, x⟩ := (h n p).1; let ⟨j, y⟩ := (k n p).1; ⟨(i, j), (map_add ..).trans (congrArg₂ _ x y)⟩,
      Set.forall_mem_range.2 fun _ => (map_add ..).trans_le (add_le_add ((h n p).2 ⟨_, rfl⟩) ((k n p).2 ⟨_, rfl⟩))⟩⟩

theorem greatest_segment (φ) (N : ℕ) (p) : IsGreatest (.range fun j => X.val n₀ p (![0, N • φ] j)) (N * max (X.val n₀ p φ) 0) := by
  rw [mul_max_of_nonneg _ _ N.cast_nonneg]; exact ⟨by simpa [eq_comm] using le_total .., Set.forall_mem_range.2 (by simp)⟩

theorem shape_segment {υ} (h : X.InChart υ) (N : ι → ℕ) : ∀ᶠ n₀ in atTop, IsShape n₀ X (fun n => (N n : ℝ) • (υ ⊔ 0)) 2 :=
  h.eventually.mono fun _ ⟨φ, e⟩ => e ▸ ⟨Fin 2, inferInstance, inferInstance, Nat.card_fin 2, _, fun n => greatest_segment φ (N n)⟩

theorem IsShape.exists_poly {k} (h : IsShape n₀ X u k) (m : ∀ n, u n ∈ Deg H) : ∃ (r : _) (Q : Products.Lat.Poly ι X H n₀ r), r = k - 1 ∧ ∀ n, (Q.deg n).1 = u n := by
  obtain ⟨κ, _, _, rfl, v, h⟩ := h
  obtain ⟨r, e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := κ)).ne'
  let f := (Finite.equivFinOfCardEq e).symm
  exact ⟨r, ⟨(⟨_, m ·⟩), (v · ∘ f), fun n p => (congrArg (IsGreatest · _) (f.surjective.range_comp _)).mpr (h n p)⟩, by omega, fun _ => rfl⟩

theorem exists_diagonal {J : Type} [Countable J] {l : Filter ℕ} (le : l ≤ atTop) {p : J → ℕ → ℕ → Prop} (h : ∀ j M, ∀ᶠ L in l, p j M L) :
    ∃ M : ℕ → ℕ, Tendsto M l atTop ∧ ∀ j, ∀ᶠ L in l, p j (M L) L := by
  classical
  obtain ⟨f, inj⟩ := exists_injective_nat J
  have k (M) : ∀ᶠ L in l, M ≤ L ∧ ∀ j, f j ≤ M → p j M L := ((eventually_ge_atTop M).filter_mono le).and ((eventually_all_finite ((Set.finite_Iic M).preimage inj.injOn)).2 fun j _ => h j M)
  exact ⟨fun L => Nat.findGreatest (fun M => ∀ j, f j ≤ M → p j M L) L, tendsto_atTop.2 fun M => (k M).mono fun _ k => Nat.le_findGreatest k.1 k.2,
    fun j => (k (f j)).mono fun L k => Nat.findGreatest_spec (P := fun M => ∀ j, f j ≤ M → p j M L) k.1 k.2 j (Nat.le_findGreatest k.1 k.2)⟩

theorem eventually_deg {u : P → ℝ} (c : IsConvex u) : ∀ᶠ H in polars P, u ∈ Deg H := polars_mem (Tests.Space.mem_div (Y := convex P) c)

end

variable {G : Given} (C : Choices G) (i : Fin 2)

theorem frame_pulls : Exact.Pulls (factorWithNearLine C i) := by
  have k : Exact.Pulls _ := (C.lifting_total.andThen (C.lifting_side i)).pulls
  fin_cases i; exacts [fun _ c => Line.isConvex_fst (k.map c), Exact.Pulls.map (ρ := fun q : C.Two × ℝ => (C.side 1 q.1).1.1) fun _ c => Line.isConvex_fst (k c)]

theorem inChart_unit (j) : C.top.InChart (unit C j) := by
  have k {P : Type} [Divisors P] {d} {X : Summit.Model P d} {u} (h : X.InChart u) := h.pull X.toLine
  fin_cases j
  exacts [Model.inChart_snd, k Model.inChart_snd, k (k Model.inChart_snd), k (k (k Model.inChart_snd)), k (k (k (k Model.inChart_snd))), k (k (k (k (k Model.inChart_snd))))]

abbrev wall : C.T.P × ℝ → ℝ := C.classes.near.Z ∘ Prod.map (Exact.place C.k 0) id

theorem plus_wall : IsPlus (wall C) := IsPlus.pull ⟨(C.classes.near.dominates _ (.inl rfl)).convex, C.classes.near.nonneg⟩ (Exact.pulls_place 0).map

theorem exists_round : ∃ R, IsPlus R ∧ IsConvex (R - C.classes.near.H ∘ Prod.map (Exact.place C.k 0) id) := by
  have c := (Exact.pulls_place 0).map C.classes.near.convex
  obtain ⟨k, p, l⟩ := exists_majorant c
  exact ⟨_, ⟨Divisors.add_mem c (isPlus_majorant.smul p).1, neg_le_iff_add_nonneg'.1 (le_sup_right.trans l)⟩, by simpa only [add_sub_cancel_left] using (isPlus_majorant.smul p).1⟩

def lens (N : ℝ) : C.Top → ℝ := ((exists_round C).choose + N • wall C) ∘ factorWithNearLine C i

theorem plus_lens {N} (p : 0 ≤ N) : IsPlus (lens C i N) := ((exists_round C).choose_spec.1.add ((plus_wall C).smul p)).pull (frame_pulls C i)

variable {C} in
structure IsStandardFrame {Q H} (F : C.Frame Q H) (𝒰 : Filter ℕ) (M : ℕ → ℕ) : Prop where
  polytope (i : Fin 2) : IsConvex (Q i)
  lim : Tendsto F.L F.frame.𝒰 𝒰
  large (n : F.ι) : 1 ≤ F.N' n
  small (n : F.ι) : F.c n = (M (F.L n) + 1 : ℝ)⁻¹
  ratio (n : F.ι) : exp (F.L n / 9) * F.N n ≤ (M (F.L n) + 1) * F.N' n
  round (n : F.ι) : (F.frame.round n).1 = lens C 0 (F.N' n) + F.N' n • F.edge (F.L n)
  zero (n : F.ι) : F.frame.fast.vertex n 0 = 0

set_option maxHeartbeats 800000 in
theorem exists_frame (charts : ∀ z ∈ [C.fast, C.slow], ∃ u, C.total.InChart u ∧ u ⊔ 0 = legUnit • z) {Q : Fin 2 → C.T.P → ℝ} {k : Fin 2 → ℕ}
    (cQ : ∀ i, IsConvex (Q i)) (shape : ∀ i, ∀ᶠ n₀ in atTop, IsShape n₀ C.top (fun _ : ℕ × ℕ => Q i ∘ C.place i) (k i)) (pad)
    {edge : ℕ → C.Top → ℝ} (edge_le : ∃ K > (0 : ℝ), ∀ L, IsPlus (edge L) ∧ C.top.Pseudo (K • legs C - edge L)) {𝒰 : Filter ℕ} [𝒰.NeBot] (le : 𝒰 ≤ atTop)
    {M : ℕ → ℕ} (lim : Tendsto M 𝒰 atTop) (slow : ∀ᶠ L in 𝒰, (M L + 1 : ℝ) ^ 2 ≤ exp (L / 9)) :
    ∀ᶠ H in polars C.Top, C.top.IsBig H.1 → ∃ F : C.Frame Q H, F.frame.r₁ = k 1 * 8 - 1 ∧ F.pad = pad ∧ F.edge = edge ∧ IsStandardFrame F 𝒰 M := by
  let N (n : ℕ × ℕ) := (M n.1 + 1) * (n.2 + 1)
  let N' (n : ℕ × ℕ) := ⌈exp (n.1 / 9)⌉₊ * (n.2 + 1)
  have round (n : ℕ × ℕ) := ((plus_lens C 0 (N' n).cast_nonneg).add ((edge_le.choose_spec.2 n.1).1.smul (N' n).cast_nonneg)).1
  have each (i) : ∀ᶠ n₀ in atTop, IsShape n₀ C.top (fun n => Q i ∘ C.place i + ((N n : ℝ) • C.farPoints i + (N' n : ℝ) • (C.nearLine i ⊔ 0))) (k i * (2 * 2 * 2)) := by
    filter_upwards [shape i, eventually_all.2 fun j => (shape_segment (inChart_unit C j) N).and (shape_segment (inChart_unit C j) N')] with n₀ q k
    have pair (a b) := by simpa only [← smul_add] using (k a).1.add (k b).1
    fin_cases i; exacts [q.add ((pair 5 4).add (k 1).2), q.add ((pair 3 2).add (k 0).2)]
  obtain ⟨⟨u, cu, eu⟩, v, cv, ev⟩ := List.forall_iff_forall_mem.2 charts
  obtain ⟨n₀, each, ⟨a, ea⟩, b, eb⟩ := ((eventually_all.2 each).and ((cu.pull (lifting C 0).hom.some).eventually.and (cv.pull (lifting C 0).hom.some).eventually)).exists
  filter_upwards [eventually_countable_forall.2 fun n : ℕ × ℕ => (eventually_all.2 fun i => eventually_deg (Divisors.add_mem ((lifting C i).pulls (cQ i))
      (((plus_far C i).smul (N n).cast_nonneg).add ((isPlus_point (unit_near C i)).smul (N' n).cast_nonneg)).1)).and ((eventually_deg (round n)).and
      (eventually_deg (Divisors.add_mem (pad.isConvex n.1).1 (Divisors.smul_mem (N n).cast_nonneg (pad.isConvex n.1).2)))),
    eventually_deg (plus_legs C).1.1, eventually_deg (plus_legs C).2.1] with H mem m₁ m₂ big
  choose r poly count eq using fun i => (each i).exists_poly (mem · |>.1 i)
  have : (𝒰.curry (atTop : Filter ℕ)).NeBot := ⟨fun e => let ⟨_, h⟩ := (eventually_curry_iff.1 (eventually_false_iff_eq_bot.2 e)).exists; h.exists.choose_spec⟩
  obtain ⟨𝒱, sub⟩ := Ultrafilter.exists_le (𝒰.curry (atTop : Filter ℕ))
  have first : Tendsto Prod.fst 𝒱.1 𝒰 := tendsto_fst.mono_left (sub.trans curry_le_prod)
  have pN (n) : (0 : ℝ) < N n := by positivity
  have pN' (n) : 0 < N' n := by positivity
  have small := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.comp (lim.comp first)
  have ceil (L : ℕ) : ⌈exp (L / 9)⌉₊ ≤ 2 * exp (L / 9) := Nat.ceil_le_two_mul (le_trans (by norm_num) (Real.one_le_exp (by positivity)))
  let F : Products.Lat.Frame (ℕ × ℕ) C.top H := ⟨𝒱, ⟨_, first.mono_right le⟩, n₀, _, _, poly 1, poly 0,
    ⟨fun n => (N' n : ℝ) • legUnit • ⟨_, m₁⟩, fun n => ![0, N' n • a], fun n p => by convert greatest_segment a (N' n) p using 1; exact congrArg (_ * ·) ((congrFun eu _).symm.trans (congrArg (max · 0) (congrFun ea p).symm))⟩,
    ⟨fun n => ((⌈exp (n.1 / 9)⌉₊ * N n : ℕ) : ℝ) • legUnit • ⟨_, m₂⟩, fun n => ![0, (⌈exp (n.1 / 9)⌉₊ * N n) • b], fun n p => by
      convert greatest_segment b (⌈exp (n.1 / 9)⌉₊ * N n) p using 1; exact congrArg (_ * ·) ((congrFun ev _).symm.trans (congrArg (max · 0) (congrFun eb p).symm))⟩,
    fun n => ⟨_, (mem n).2.1⟩, fun n => ⟨_, (mem n).2.2⟩ + (M n.1 + 1 : ℝ)⁻¹ • (convex _).polar H, round,
    fun n => ⟨(M n.1 + 1)⁻¹, by positivity, (congrArg IsConvex (add_sub_cancel_right ..)).mpr (Divisors.add_mem (pad.isConvex n.1).1 (Divisors.smul_mem (pN n).le (pad.isConvex n.1).2))⟩, big⟩
  refine ⟨{ ι := ℕ × ℕ, countable := inferInstance, frame := F, L := Prod.fst, N := (N ·), N' := (N' ·), c n := (M n.1 + 1 : ℝ)⁻¹, pad, edge, edge_le
            rational n := ⟨N n, N' n, (Rat.cast_natCast _).symm, (Rat.cast_natCast _).symm⟩
            pos n := ⟨pN n, Nat.cast_pos.2 (pN' n), by positivity⟩
            lim := fun _ m => sub ((le m :) |> (Eventually.mono · fun L h => (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).const_mul_atTop' (M L).succ_pos)).eventually h))
            small := small.congr fun _ => one_div _
            early := ⟨fun L => (M L + 1 : ℝ)⁻¹, fun _ => by positivity, rfl⟩
            between := ⟨squeeze_zero' (.of_forall fun _ => by positivity) ((first.eventually slow).mono fun n l => ?_) small,
              squeeze_zero (fun _ => by positivity) (fun n => ?_) (mul_zero (2 : ℝ) ▸ small.const_mul 2)⟩
            one := eq 1, two := eq 0, fast _ := (smul_comm ..).trans (smul_smul ..), slow _ := by rw [mul_assoc, ← Nat.cast_mul]; exact (smul_comm ..).trans (smul_smul ..)
            round := ⟨_, (exists_round C).choose_spec.1.1, (exists_round C).choose_spec.1.2, fun _ => rfl⟩
            rest _ := rfl }, count 1, rfl, rfl, cQ, first, fun n => Nat.one_le_cast.2 (pN' n), fun _ => rfl, fun n => ?_, fun _ => rfl, fun _ => rfl⟩
  all_goals simp only [N, N', Function.comp]; push_cast
  · grw [← Nat.le_ceil, ← l]; exact le_of_eq (by field_simp)
  · grw [ceil]; exact le_of_eq (by field_simp)
  · grw [← Nat.le_ceil]; exact le_of_eq (by ring)

end FormsAsCovers.Summit.Near.Top
