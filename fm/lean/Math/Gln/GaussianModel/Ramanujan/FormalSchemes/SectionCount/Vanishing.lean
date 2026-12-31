import Gln.GaussianModel.Ramanujan.FormalSchemes.SectionCount.Koszul
import Gln.GaussianModel.Ramanujan.FormalSchemes.SectionCount.Jets

namespace RamanujanBound.Formal.Count
open Filter Topology Space IsLocalRing Finset ENNReal
open Submodule (span mem_iInf)
open MvPowerSeries (C)
variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed k] {𝔛 : Space k p} {R : Type} [Ring R] [Algebra k R]
  {𝔞 : 𝔛.Z → Ideal 𝔛.Series} {n : ℤ} {F : Over 𝔛 R} (𝒱 : 𝔛.LocalSystem R)

scoped instance : SMulCommClass (Fn 𝔛) R (Over 𝔛 R) := .symm ..

noncomputable abbrev times (R : Type) [Ring R] [Algebra k R] (g : Fn 𝔛) : Over 𝔛 R →ₗ[R] Over 𝔛 R := DistribSMul.toLinearMap R _ g

noncomputable abbrev glob (𝔞 : 𝔛.Z → Ideal 𝔛.Series) (n : ℤ) : Submodule R (Over 𝔛 R) := ⨅ x, rows 𝒱 𝔞 n x

variable (R) in
noncomputable def ofScalar : Fn 𝔛 →ₛₗ[algebraMap k R] Over 𝔛 R where
  toFun f y := f y • 1
  map_add' _ _ := funext fun _ => add_smul ..
  map_smul' c f := funext fun y => by simp [smul_eq_scalar, MvPowerSeries.smul_eq_C_mul, -algebraMap_smul]

theorem smul_ofScalar (r : R) (f : Fn 𝔛) (y) : r • ofScalar R f y = f y • C r := by simp [ofScalar, MvPowerSeries.smul_eq_C_mul]

variable (𝔞) in
noncomputable def zeros : Submodule k (Fn 𝔛) := (Ideal.pi 𝔞).restrictScalars k

theorem glob_triv_le {s : Set (Fn 𝔛)} (h : sec 𝔞 n ≤ zeros 𝔞 ⊔ span k s) : glob (triv 𝔛 R) 𝔞 n ≤ null R 𝔞 ⊔ span R (ofScalar R '' s) := fun F m => by
  have m (x) := hom_triv.1 ((mem_iInf _).1 m x)
  obtain ⟨T, e⟩ := eventually_expand (K := .univ) fun x _ => m x
  rw [← sub_add_cancel F (∑ i ∈ T, base k R i • ofScalar R (part i F))]
  refine add_mem (Submodule.mem_sup_left fun y => by simpa [smul_ofScalar] using e y trivial) (sum_mem fun i _ => Submodule.smul_mem _ _ ?_)
  obtain ⟨f, z, g, j, e⟩ := Submodule.mem_sup.1 (h fun x => (m x).1 i)
  rw [← e, map_add]
  exact Submodule.add_mem_sup (null_smul z 1) (Submodule.image_span_subset_span _ s ⟨g, j, rfl⟩)

variable {𝒱} in
theorem Factor.mem_null (P : Factor 𝔞 𝒱) (h : ∀ a, F * P.col a ∈ null R 𝔞) : F ∈ null R 𝔞 := fun y =>
  let ⟨a, u⟩ := P.cover.unit y
  (Submodule.smul_mem_iff_of_isUnit _ u).1 ((Submodule.sub_mem_iff_right _ (null_mul (h a) _)).1 (P.mul a F) y)

variable {𝒱} in
theorem Factor.mul_col (P : Factor 𝔞 𝒱) (h : F ∈ glob 𝒱 𝔞 n) (a) : F * P.col a ∈ glob (triv 𝔛 R) 𝔞 (n + P.w) :=
  (mem_iInf _).2 fun x => hom_mul ((mem_iInf _).1 h x) (P.col_mem a x)

variable (𝔛) in
theorem exists_growth : ∃ C : ℕ, ∀ n : ℤ, ∃ s : Finset (Fn 𝔛), #s ≤ C * (n + C).toNat ^ 𝔛.r ∧ sec 𝔛.idealAt n ≤ zeros 𝔛.idealAt ⊔ span k s := by
  classical
  obtain ⟨e, b, h⟩ := 𝔛.exists_finiteMap
  choose g e using red_surjective (𝔛 := 𝔛)
  refine (isFinite_onZ h).growth.imp fun C h n => let ⟨s, c, l⟩ := h n; ⟨s.image g, card_image_le.trans c, fun f m => ?_⟩
  obtain ⟨g, m, e⟩ : red f ∈ (span k (g '' s)).map red.toLinearMap := by simpa [Submodule.map_span, Set.image_image, e] using l ⟨f, m, rfl⟩
  exact Submodule.mem_sup.2 ⟨f - g, red_eq.1 e.symm, g, by simpa using m, sub_add_cancel ..⟩

structure Acyclic (n : ℤ) : Prop where
  zero : glob 𝒱 𝔛.idealAt n ≤ null R 𝔛.idealAt
  one : cousin (rows 𝒱 𝔛.idealAt n) ≤ solved (rows 𝒱 𝔛.idealAt n) ⊤

theorem exists_acyclic : ∃ B : ℕ, ∀ n : ℤ, n + B ≤ 0 → Acyclic 𝒱 n := by
  obtain ⟨P⟩ := nonempty_factor 𝒱 (pow_one 𝔛.idealAt).le
  obtain ⟨⟨C, h⟩, w, u, v, pr, su, sv⟩ := And.intro (exists_growth 𝔛) (exists_solves 𝒱)
  have zero {n : ℤ} (l : n + P.w + C ≤ 0) : glob 𝒱 𝔛.idealAt n ≤ null R 𝔛.idealAt := fun F m => P.mem_null fun a => by
    obtain ⟨s, c, h⟩ := h (n + P.w)
    obtain rfl : s = ∅ := by simpa [Int.toNat_of_nonpos l, (two_pos.trans_le 𝔛.two_le).ne'] using c
    simpa using glob_triv_le h (P.mul_col m a)
  refine ⟨C + P.w.toNat + 2 * w, fun n l => ⟨zero (by omega), fun F c => ?_⟩⟩
  obtain ⟨⟨E, a⟩, G, b⟩ := And.intro (su.out c) (sv.out c)
  have z := zero (n := w + (w + n)) (by omega) ((mem_iInf _).2 (cross_mem su.mem sv.mem a b))
  obtain ⟨E, h⟩ := pr.solve su.mem a (fun _ => zero_mem _) (by simpa using add_mem (null_le_cut (u := u) z) (smul_mem_cut u G))
  exact ⟨E, trivial, h⟩

noncomputable def near (S : Finset 𝔛.Z) (N : ℕ) (y : 𝔛.Z) : Ideal 𝔛.Series := ⨅ _ : y ∈ S, maximalIdeal _ ^ N

theorem exists_glob_jets (S : Finset 𝔛.Z) : ∃ a : ℕ, ∀ (N : ℕ) (l : ℤ), 0 < N → a * N ≤ l → null R (near S N) ⊔ glob 𝒱 𝔛.idealAt l = ⊤ := by
  obtain ⟨P⟩ := nonempty_factor 𝒱 (pow_one 𝔛.idealAt).le
  obtain ⟨⟨c, j⟩, h, one⟩ := And.intro (exists_jets S) P.cover.exists_partition
  refine ⟨c + (P.e - P.w).toNat, fun N l pos le => eq_top_iff.2 fun F _ => ?_⟩
  rw [← one_smul (Fn 𝔛) F, ← one, sum_smul]
  refine sum_mem fun a _ => ?_
  rw [mul_comm, mul_smul, ← Submodule.sub_mem_iff_right (x := h a • F * P.col a * P.row a)]
  · exact Submodule.mem_sup_right ((mem_iInf _).2 fun _ => rows_null (P.mul a _))
  generalize h a • F * P.col a = G
  choose f m e using fun i => j N (l - (P.e - P.w)) (by push_cast at le; nlinarith [Int.self_le_toNat (P.e - P.w)]) (part i G)
  obtain ⟨T, fin⟩ := (S.finite_toSet.biUnion fun y _ => (Finsupp.finite_of_degree_lt N).biUnion fun β _ =>
    ((base k R).repr ((G y).coeff β)).hasFiniteSupport).exists_finset
  refine Submodule.mem_sup.2 ⟨(G - _) * P.row a, null_mul (fun y => mem_nul_iff_slice_mem.2 fun i => (mem_iInf _).2 fun s => ?_) _, _, (mem_iInf _).2 fun x =>
    hom_mul (hom_triv.2 (Reg.sum (s := T) fun i => .tmul (m i x) (base k R i))) (P.row_mem a x), by rw [sub_mul, sub_add_cancel]⟩
  classical
  by_cases t : i ∈ T
  · simpa [Finsupp.single_apply, t] using neg_mem (e i y s)
  · suffices slice 𝔛 i (G y) ∈ maximalIdeal _ ^ N by simpa [Finsupp.single_apply, t]
    exact mem_maximalIdeal_pow.2 fun α l => by_contra fun z => t ((fin i).2 (Set.mem_biUnion s (Set.mem_biUnion l z)))

variable [RankRing R]

theorem exists_h0_le : ∃ C : ℕ, ∀ (l : ℕ) (n : ℤ), 0 < l → n ≤ l → rel (glob 𝒱 𝔛.idealAt n) (null R 𝔛.idealAt) ≤ C * l ^ 𝔛.r := by
  classical
  obtain ⟨P⟩ := nonempty_factor 𝒱 (pow_one 𝔛.idealAt).le
  obtain ⟨⟨C, h⟩, D, d⟩ := And.intro (exists_growth 𝔛) (ENNReal.exists_nat_gt (dim_ne_top (R := R) (M := R)))
  refine ⟨P.m * C * (1 + P.w.toNat + C) ^ 𝔛.r * D, fun l n pos le => ?_⟩
  obtain ⟨s, c, h⟩ := h (n + P.w)
  calc _ ≤ rel (glob 𝒱 𝔛.idealAt n) (⨅ a, (null R 𝔛.idealAt).comap (.mulRight R (P.col a))) := rel_anti fun F _ m => P.mem_null ((mem_iInf _).1 m)
    _ ≤ ∑ _ : Fin P.m, #(s.image (ofScalar R)) * dim R R := (rel_iInf_le _).trans <| sum_le_sum fun a _ => (rel_map ..).ge.trans <|
      rel_le_card (Submodule.map_le_iff_le_comap.2 fun F m => by simpa using glob_triv_le h (P.mul_col m a))
    _ ≤ ∑ _ : Fin P.m, (C * ((1 + P.w.toNat + C) * l) ^ 𝔛.r : ℕ) * (D : ℝ≥0∞) := by
      gcongr
      refine card_image_le.trans (c.trans ?_)
      gcongr
      rw [Int.toNat_le]; push_cast; nlinarith [Int.self_le_toNat P.w]
    _ = _ := by simp [mul_pow]; ring

variable {𝒱} in
theorem Pair.h1_le {w : ℤ} {u v : Fn 𝔛} (pr : Pair u v) (su : Solves 𝒱 w u) (sv : Solves 𝒱 w v) :
    h1 (rows 𝒱 𝔛.idealAt n) ⊤ ≤ rel (glob 𝒱 𝔛.idealAt (w + (w + n))) (null R (cut u)) := by
  let Γ : Submodule R ((𝔛.Z → Over 𝔛 R) × Over 𝔛 R) :=
    ⨅ x, (rows 𝒱 𝔛.idealAt (w + n) x).comap (times R u ∘ₗ .proj x ∘ₗ .fst R (𝔛.Z → Over 𝔛 R) _ - .snd R _ _)
  have mem {F E} : (F, E) ∈ Γ ↔ ∀ x, u • F x - E ∈ rows 𝒱 𝔛.idealAt (w + n) x := mem_iInf _
  refine (rel_le_rel Γ (P' := (null R (cut u) ⊔ glob 𝒱 𝔛.idealAt (w + (w + n))).comap (times R v)) (Q' := (null R (cut u)).comap (times R v))
    (fun F c => ?_) fun F E m z => ?_).trans ((rel_map ..).ge.trans (rel_mono (Submodule.map_comap_le ..)))
  · obtain ⟨⟨E, a⟩, G, b⟩ := And.intro (su.out c) (sv.out c)
    exact ⟨E, Submodule.mem_sup.2 ⟨_, smul_mem_cut u G, _, (mem_iInf _).2 (cross_mem su.mem sv.mem a b), add_sub_cancel (u • G) (v • E)⟩, mem.2 a⟩
  · obtain ⟨E, h⟩ := pr.solve su.mem (mem.1 m) (fun _ => zero_mem _) (by rw [sub_zero]; exact z)
    exact ⟨E, trivial, h⟩

theorem exists_h1_le : ∃ C : ℕ, ∀ (l : ℕ) (n : ℤ), 0 < l → n ≤ l → h1 (rows 𝒱 𝔛.idealAt n) ⊤ ≤ C * l ^ (𝔛.r - 1) := by
  obtain ⟨⟨C, h⟩, w, u, v, pr, su, sv⟩ := And.intro (exists_h0_le 𝒱) (exists_solves 𝒱)
  let Δ (n) := rel (glob 𝒱 𝔛.idealAt n) (null R (cut u))
  have sm {g n F} (s : Solves 𝒱 w g) (m : F ∈ glob 𝒱 𝔛.idealAt n) : g • F ∈ glob 𝒱 𝔛.idealAt (w + n) :=
    (mem_iInf _).2 fun x => rows_smul s.mem ((mem_iInf _).1 m x)
  have grow (n : ℤ) (m : ℕ) : Δ n ≤ Δ (m * w + n) ∧ m * Δ n ≤ rel (glob 𝒱 𝔛.idealAt (m * w + n)) (null R 𝔛.idealAt) := by
    induction m with
    | zero => simp
    | succ m i =>
      rw [show (m + 1 : ℕ) * w + n = w + (m * w + n) by push_cast; ring, rel_add (null_le_cut (u := u)), Nat.cast_succ, add_one_mul, add_comm _ (Δ n)]
      have : Δ n ≤ Δ _ := i.1.trans (rel_le_of_comap (times R v) (fun _ => sm sv) fun _ _ => null_div pr.right)
      exact ⟨this, add_le_add this (i.2.trans (rel_le_of_comap (times R u) (fun F m => ⟨sm su m, smul_mem_cut u F⟩) fun _ _ => null_div pr.left))⟩
  refine ⟨C * (3 * w + 1) ^ 𝔛.r, fun l n pos le => (pr.h1_le su sv).trans ?_⟩
  refine (ENNReal.mul_le_mul_iff_right (a := l) (by simpa using pos.ne') (by simp)).1
    ((grow _ l).2.trans ((h ((3 * w + 1) * l) _ (by positivity) (by push_cast; nlinarith)).trans_eq ?_))
  push_cast
  rw [mul_pow, ← mul_pow_sub_one (two_pos.trans_le 𝔛.two_le).ne' (l : ℝ≥0∞)]; ring

end RamanujanBound.Formal.Count
