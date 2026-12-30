import Gln.GaussianModel.Varieties.Jets.Main
import Gln.GaussianModel.Varieties.Jets.VanishingOrder
import Gln.GaussianModel.Varieties.Jets.Reduced
import Gln.GaussianModel.Cohomology.Variety.Immersion

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Jets
open RamanujanBound RamanujanBound.Variety Filter MvPolynomial

set_option maxHeartbeats 600000

variable {X Y : Variety Qbar} {S T : Blocks} [e : Embedded X S] [e' : Embedded Y T]

def sat (J : Ideal X.A) : Ideal X.A := (X.torsion (X.A ⧸ J)).comap J.mkQ

section
omit e e'
variable {J K : Ideal X.A} {f : X.A}

theorem mem_sat : f ∈ sat J ↔ ∀ a ∈ X.irr, ∃ n : ℕ, a ^ n * f ∈ J := forall₂_congr fun _ _ => exists_congr fun _ => Submodule.Quotient.mk_eq_zero _

theorem mem_sat_prime : f ∈ sat J ↔ ∀ Q : Ideal X.A, Q.IsPrime → (∀ a, a * f ∈ J → a ∈ Q) → X.irr ≤ Q :=
  mem_sat.trans <| show X.irr ≤ Ideal.radical (Submodule.comap (LinearMap.mulRight _ f) J) ↔ _ by
    rw [Ideal.radical_eq_sInf, le_sInf_iff]; exact forall_congr' fun _ => and_imp.trans forall_comm

theorem sat_mono (l : J ≤ K) : sat J ≤ sat K := fun _ h => mem_sat.2 fun a m => (mem_sat.1 h a m).imp fun _ => (l ·)

theorem proj_mem_sat [X.Homog J] (h : f ∈ sat J) (g) : X.O.proj g f ∈ sat J :=
  toH_eq_zero.1 (X.O.proj_mem_of_mem (S := (CategoryTheory.CategoryStruct.comp (X.O.toQuot J) (X.O.quot J).toH).hom.ker) (toH_eq_zero.2 h) g)

theorem map_mem_sat (φ : Map Y X) (h : f ∈ sat J) : φ.ring f ∈ sat (J.map φ.ring) := φ.mem_torsion (J.mapQ (J.map φ.ring) φ.ring.toSemilinearMap fun _ => Ideal.mem_map_of_mem φ.ring) h

end

variable (X) in
def pointIdeal (i : S.ι) (q : (S.factor i).Var → Qbar) : Ideal X.A := .map (aeval (R := Qbar) (e.system i).val) (.span {f | eval q f = 0 ∧ ∃ n, f.IsHomogeneous n})

instance (i q) : X.Homog (pointIdeal X i q) := by
  rw [pointIdeal, Ideal.map_span]
  exact homog_span _ (Set.forall_mem_image.2 fun f ⟨_, _, h⟩ =>
    ⟨_, Set.mem_of_eq_of_mem (comp_aeval_apply _ e.reduce f).symm (e.reduce_mem (S.aeval_mem_forms h))⟩)

variable (X) in
abbrev ball (q : ∀ i, (S.factor i).Var → Qbar) (n : S.ι → ℕ) : Ideal X.A := ⨆ i, pointIdeal X i (q i) ^ n i

theorem mark_mem_Icc (q) (s : S.ι → ℝ) (u) : (Blocks.Mark.ideal (fun i => [({f | eval (q i) f = 0}, s i)]) u).map e.reduce ∈
    Set.Icc (ball X q fun i => ⌈s i * u i⌉₊) (sat (ball X q fun i => ⌈s i * u i⌉₊)) := by
  simp only [Blocks.Mark.ideal, Ideal.map_iSup, Ideal.map_mapₐ, ball, pointIdeal, ← Ideal.map_pow,
    fun i => (AlgHom.ext (reduce_rename i) : e.reduce.comp (rename (Sigma.mk i)) = _)]
  refine ⟨iSup_mono fun i => Ideal.map_mono fun f h => Factor.Mark.mem_ideal.2 fun j => ⟨0, Ideal.mem_sup_left (by simpa [Factor.Mark.product])⟩,
    iSup_le fun i => Ideal.map_le_iff_le_comap.2 fun f h => mem_sat_prime.2 fun Q prime l => e.irr_le_iff.2 ⟨i, fun j => ?_⟩⟩
  obtain ⟨n, h⟩ := Factor.Mark.mem_ideal.1 h j
  obtain ⟨a, x, b, y, sum⟩ := Submodule.mem_sup.1 h
  replace sum := congrArg (aeval (e.system i).val) sum
  rw [map_add, aeval_ideal y, add_zero, map_mul, map_pow, aeval_X] at sum
  exact prime.mem_of_pow_mem n (l _ (Ideal.mem_iSup_of_mem i (sum ▸ Ideal.mem_map_of_mem _ (by simpa [Factor.Mark.product] using x))))

variable (X) in
def near (q : ∀ i, (S.factor i).Coords) (n : S.ι → ℕ) : Ideal X.A := ⨆ i, atPoint (e.system i).val (q i).1 ^ n i

theorem ball_le_near (q n) : ball X (fun i => (q i).1) n ≤ near X q n := iSup_mono fun i => Ideal.pow_right_mono
  (Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 fun f h => by simpa [h.1] using sub_mem_atPoint (e.system i).val (q i).1 f)) _

theorem sub_mem_near (q a) : a - algebraMap Qbar _ ((ofCoords X q).eval a) ∈ ⨆ i, atPoint (e.system i).val (q i).1 := by
  obtain ⟨f, rfl⟩ := e.surjective a
  rw [ofCoords_reduce, aeval_unique e.reduce]
  exact Ideal.span_le.2 (Set.range_subset_iff.2 fun v : S.Var => by exact Ideal.mem_iSup_of_mem v.1 (Ideal.subset_span ⟨v.2, rfl⟩)) (sub_mem_atPoint _ _ f)

variable (X) in
theorem exists_points_eq_zero_of_mem_sat_near (L : ℕ) : ∃ P : Finset (∀ i, (S.factor i).Coords), ∀ n : S.ι → ℕ, (∀ i, 0 < n i) → ∀ g, (∀ i, e.degree.symm g i ≤ L * n i) →
    ∀ f ∈ X.deg g, (∀ q ∈ P, f ∈ sat (near X q n)) → f = 0 := by
  classical
  choose P mem test using fun i => exists_points_ideal (S.factor i).ideal L
  let Q (b : ∀ i, P i) (i) : (S.factor i).Coords := ⟨b i, (mem i _ (b i).2).imp_right ideal_le_ker.1⟩
  refine ⟨.image Q .univ, fun n pos => e.degree.surjective.forall.2 fun g l f m h => ?_⟩
  obtain ⟨f, hf, rfl⟩ := (e.deg_eq g).le m
  refine eq_zero_of_eval fun q => ?_
  rw [AlgHom.toLinearMap_apply, ofCoords_reduce]
  refine eval_eq_zero_of_blocks (g := g) (fun i (b : P i) => atPoint (MvPolynomial.X (R := Qbar)) b.1 ^ n i ⊔ (S.factor i).ideal) (fun i => (q i).1)
    (fun i f d h => test i _ (pos i) f (d.trans (by simpa using l i)) (by simpa only [Subtype.forall] using h) _ (q i).2.1 (ideal_le_ker.2 (q i).2.2)) hf fun b => ?_
  obtain ⟨y, irr, nz⟩ := SetLike.not_le_iff_exists.1 (ofCoords X (Q b)).relevant
  obtain ⟨r, m⟩ := mem_sat.1 (h (Q b) (by simp)) y irr
  replace m := mem_of_mul_mem ((map_pow ..).trans_ne (pow_ne_zero r nz))
    (SetLike.le_def.1 (iSup_le fun i _ h => ⟨n i, Ideal.mem_iSup_of_mem i (Ideal.pow_mem_pow h _)⟩) (sub_mem_near (Q b) (y ^ r))) m
  rw [iSup_congr fun _ => Ideal.map_sup .., iSup_sup_eq, ← Blocks.ideal_eq_iSup, show S.ideal Qbar = RingHom.ker e.reduce from Ideal.ext fun _ => e.reduce_eq_zero.symm,
    ← Ideal.comap_map_of_surjective' _ e.surjective]
  simpa only [Ideal.map_iSup, Ideal.map_pow, map_atPoint, rename_X] using! m

theorem along_mem_sat (p : Map Y X) [p.Linear] {D : FirstVariableOperator X} {o n m : S.ι → ℕ} (kills : ∀ i, D.Kills (affine e i ^ (o i + 1))) (l : n + o ≤ m) {q} {H : Ideal Y.A}
    (le : (ball X q n).map p.ring ≤ H) {f} (h : f ∈ sat ((ball X q m).map (X.fst Y).ring ⊔ H.map (X.snd Y).ring)) : D.along p f ∈ sat H := by
  let K := H.map (X.snd Y).ring ⊔ (⨆ i, affine e i ^ (o i + 1)).map (cross p).ring
  have high (i) : affine e i ^ (o i + 1) ≤ K.comap (cross p).ring := fun _ m => Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (Ideal.mem_iSup_of_mem i m))
  replace h : f ∈ sat K := sat_mono (sup_le (Ideal.map_le_iff_le_comap.2 (iSup_le fun i a h => by
    have one : (pointIdeal X i (q i)).map (X.fst X).ring ≤ (pointIdeal X i (q i)).map (X.snd X).ring ⊔ affine e i :=
      Ideal.map_le_of_le_comap <| Ideal.map_le_of_le_comap fun f m => Submodule.mem_sup.2 ⟨_, Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ m), _, Ideal.Quotient.eq.1 <|
        AlgHom.congr_fun (algHom_ext fun j => by simpa only [AlgHom.comp_apply, aeval_X] using! Ideal.Quotient.eq.2 (diff_mem e i j) :
          ((Ideal.Quotient.mkₐ Qbar (affine e i)).comp (X.fst X).alg).comp (aeval (e.system i).val) =
            ((Ideal.Quotient.mkₐ Qbar _).comp (X.snd X).alg).comp (aeval (e.system i).val)) f, add_sub_cancel ..⟩
    rw [Ideal.mem_comap, ← pair_fst _ (p.comp (X.snd Y))]
    refine sup_le ?_ (high i) (sup_pow_le _ _ (Nat.succ_le_succ (l i) : n i + (o i + 1) ≤ _) (Ideal.pow_right_mono one _ ((Ideal.map_pow ..).le (Ideal.mem_map_of_mem _ h))))
    rw [← Ideal.map_pow]
    exact Ideal.map_le_of_le_comap fun a h => Ideal.mem_comap.2 (Ideal.mem_comap.2 (cross_snd p a ▸
      Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (le (Ideal.mem_map_of_mem _ (Ideal.mem_iSup_of_mem i h)))))))) le_sup_left) h
  refine mem_sat.2 fun y irr => ?_
  obtain ⟨r, k⟩ : (X.snd Y).ring y ∈ Ideal.radical (Submodule.comap (LinearMap.mulRight _ f) K) := (Ideal.radical_eq_sInf _).ge <| Ideal.mem_sInf.2 fun Q ⟨ann, prime⟩ => by
    obtain k | k := prime.mul_le.1 (mem_sat_prime.1 h Q prime fun _ => (ann ·))
    · obtain ⟨i, k⟩ := e.irr_le_iff.1 (Ideal.map_le_iff_le_comap (f := (X.fst Y).ring) |>.1 k)
      refine (prime.comap (X.snd Y).ring).radical_le_iff.2 (Ideal.map_le_iff_le_comap.2 (e.irr_le_iff.2 ⟨i, fun j => (Q.sub_mem_iff_right (k j)).1 ?_⟩)) (p.irr_le irr)
      simpa only [Ideal.mem_comap, diff, map_sub, pair_fst, cross_snd] using!
        (prime.comap (cross p).ring).le_of_pow_le (fun _ m => ann (K.mul_mem_right _ (high i m))) (diff_mem e i j)
    · exact k (Ideal.mem_map_of_mem _ irr)
  obtain ⟨a, ha, b, hb, (sum : _ = _ * f)⟩ := Submodule.mem_sup.1 k
  refine ⟨r, ?_⟩
  rw [← D.along_mul p, map_pow, ← sum, map_add, (FirstVariableOperator.Kills.iSup kills).along p hb, add_zero, ← mul_one a]
  exact Submodule.span_induction (p := fun a _ => ∀ c, D.along p (a * c) ∈ H) (Set.forall_mem_image.2 fun _ m c => D.along_mul p .. ▸ H.mul_mem_right _ m) (by simp)
    (fun _ _ _ _ a b c => by rw [add_mul, map_add]; exact add_mem (a c) (b c)) (fun _ _ _ a c => by rw [smul_mul_assoc, ← mul_smul_comm]; exact a _) ha 1

theorem exists_low (p : Map Y X) [p.Linear] : ∃ (a : S.ι → ℕ) (c : ℕ), ∀ L : ℕ, ∃ P : Finset (∀ i, (T.factor i).Coords), ∀ n : T.ι → ℕ, (∀ i, 0 < n i) →
    ∀ t b g h, a + t ≤ b → e.unit b - g ∈ e.cone → (∀ o ≤ t, ∀ i, e'.degree.symm (p.deg (c • e.unit b) + h - p.deg (e.unit o)) i ≤ L * n i) →
    ∀ f ∈ (X.prod Y).deg (g, h), ∀ I ≥ e.thick t, (∀ o : S.ι → ℕ, (∀ i, o i < t i) → e.power o ≤ I ∨ ∀ q ∈ P, ∀ D : FirstVariableOperator X,
      (∀ i, D.Kills (affine e i ^ (o i + 1))) → ∀ s, ∃ H ≤ near Y q n, Y.Homog H ∧ D.along p (s * f) ∈ sat H) → f ∈ sat (I.map (cross p).ring) := by
  obtain ⟨a, c, terms⟩ := exists_terms X
  refine ⟨a, c, fun L => (exists_points_eq_zero_of_mem_sat_near Y L).imp fun P test n pos t b g h l cone bound f hf I le low => mem_sat_prime.2 fun Q prime ann => ?_⟩
  by_contra rel
  have ex (φ : Map (X.prod Y) X) (i) : ∃ j, (e.system i).val j ∉ Q.comap φ.ring := by
    by_contra! h
    exact rel (φ.irr_le.trans (prime.radical_le_iff.2 (Ideal.map_le_iff_le_comap.2 (e.irr_le_iff.2 ⟨i, h⟩))))
  choose j hj using ex
  obtain ⟨v, hv⟩ := e.mem_cone.1 cone
  obtain ⟨ι, T, sum⟩ := terms t b l (j (p.comp (X.snd Y)))
  replace hf := (X.prod Y).mul_mem ((X.fst Y).map_mem (mon_mem e (j (X.fst Y)) v)) hf (l := (e.unit b, h)) (Prod.ext (add_eq_of_eq_sub hv) (zero_add h))
  have := (X.prod Y).O.proj_mem_of_mem (along_sum p sum hf) (e.unit b, p.deg (c • e.unit b) + h)
  rw [map_sub, (X.prod Y).O.proj_of_mem ((X.prod Y).mul_mem ((X.snd Y).map_mem (p.map_mem (X.pow_mem (mon_mem e _ b) c))) hf (by exact Prod.ext (zero_add _) rfl)), map_sum] at this
  refine prime.mul_notMem ((Q.comap (p.comp (X.snd Y)).ring).primeCompl.pow_mem (prod_pow_notMem (hj _) b) c) (prod_pow_notMem (hj (X.fst Y)) v) (ann _ ?_)
  rw [mul_assoc]
  refine (Submodule.sub_mem_iff_left _ (sum_mem fun r _ => ?_)).1 (Ideal.map_mono le this)
  refine Set.mem_of_eq_of_mem ((X.prod Y).O.proj_smul_right ((cross p).map_mem (T r).mem) ..) ?_
  obtain l | low := low _ (T r).lt
  · exact Submodule.smul_mem _ _ (Ideal.mem_map_of_mem _ (l (T r).power))
  refine Set.mem_of_eq_of_mem (smul_eq_zero_of_left ?_ _) (Ideal.zero_mem _)
  rw [cross_deg, Prod.mk_sub_mk, sub_self, Y.O.proj_comm (X.prod Y).O (X.snd Y).ring (Prod.mk_right_injective 0) fun _ _ => (X.snd Y).map_mem,
    test n pos _ (bound _ fun i => ((T r).lt i).le) _ (Y.O.proj_mem ..) fun q m =>
      have ⟨H, l, _, k⟩ := low q m _ (T r).kills ((X.fst Y).ring (mon e (j (X.fst Y)) v))
      sat_mono l (proj_mem_sat k _), map_zero]

variable (X) in
def pairIdeal (δ : ℝ) (u : S.ι → ℕ) (p : S.Spot) : Ideal (X.prod X).A :=
  ((p.mark.ideal u).map e.reduce).map (X.fst X).ring ⊔ (((p.dual δ).ideal u).map e.reduce).map (X.snd X).ring

theorem diag_le_point (i) (q : (S.factor i).Coords) : e.diag i ≤ (pointIdeal X i q.1).map (X.fst X).ring ⊔ (pointIdeal X i q.1).map (X.snd X).ring :=
  Ideal.span_le.2 <| Set.range_subset_iff.2 fun ⟨a, b⟩ => by
    set M := pointIdeal X i q.1
    obtain ⟨j, n : q.1 j ≠ 0⟩ := Function.ne_iff.1 q.2.1
    have m (a) : ∃ c : Qbar, (e.system i).val a - algebraMap _ _ c * (e.system i).val j ∈ M := by
      obtain ⟨c, h⟩ : ∃ c, q.1 a = c * q.1 j := ⟨_, (div_mul_cancel₀ _ n).symm⟩
      have : aeval (e.system i).val (MvPolynomial.X a - C c * MvPolynomial.X j) ∈ M := by
        unfold M pointIdeal
        apply Ideal.mem_map_of_mem
        exact Ideal.subset_span ⟨by simp [h], 1, (isHomogeneous_X Qbar a).sub (isHomogeneous_C_mul_X c j)⟩
      exact ⟨c, by simpa only [map_sub, map_mul, aeval_X, aeval_C] using this⟩
    choose c m using m
    have x (a) := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (T := M.map (X.snd X).ring) (Ideal.mem_map_of_mem (X.fst X).ring (m a)))
    have y (a) := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right (S := M.map (X.fst X).ring) (Ideal.mem_map_of_mem (X.snd X).ring (m a)))
    simp only [map_sub, map_mul, Map.Linear.commutes, sub_eq_zero] at x y
    refine Ideal.Quotient.eq.1 ?_
    simp only [map_mul]
    rw [x a, y a, x b, y b]; ring

theorem pairIdeal_le (δ : ℝ) (u : S.ι → ℕ) (p) : pairIdeal X δ u p ≤ sat ((ball X (fun i => (p.1 i).1) fun i => ⌈((p.2 i).1 : ℝ) * u i⌉₊).map (X.fst X).ring ⊔
    (ball X (fun i => (p.1 i).1) fun i => ⌈(δ - (p.2 i).1) * u i⌉₊).map (X.snd X).ring) := by
  have le (φ : Map (X.prod X) X) (s : S.ι → ℝ) : (((S.pointMark p.1 s).ideal u).map e.reduce).map φ.ring ≤ sat ((ball X (fun i => (p.1 i).1) fun i => ⌈s i * u i⌉₊).map φ.ring) :=
    Ideal.map_le_of_le_comap fun _ h => map_mem_sat φ ((mark_mem_Icc (X := X) (fun i => (p.1 i).1) s u).2 h)
  rw [pairIdeal, Blocks.Spot.mark, Blocks.Spot.dual]
  exact sup_le ((le _ _).trans (sat_mono le_sup_left)) ((le _ _).trans (sat_mono le_sup_right))

theorem thick_le_pairIdeal (δ : ℝ) (u : S.ι → ℕ) (p) : e.thick (fun i => ⌈δ * u i⌉₊) ≤ pairIdeal X δ u p := iSup_le fun i => by
  have le (s : S.ι → ℝ) : pointIdeal X i (p.1 i).1 ^ ⌈s i * u i⌉₊ ≤ ((S.pointMark p.1 s).ideal u).map e.reduce :=
    iSup_le_iff.1 (mark_mem_Icc (X := X) (fun i => (p.1 i).1) s u).1 i
  refine (Ideal.pow_right_mono (diag_le_point i (p.1 i)) _).trans ?_
  rw [pairIdeal, Blocks.Spot.mark, Blocks.Spot.dual]
  refine le_trans ?_ (sup_le_sup (Ideal.map_mono (le _)) (Ideal.map_mono (le _)))
  simp only [Ideal.map_pow]
  obtain a | a := le_total ((p.2 i).1 * u i : ℝ) 0
  · simp [Nat.ceil_eq_zero.2 a]
  obtain b | b := le_total ((δ - (p.2 i).1) * u i) 0
  · simp [Nat.ceil_eq_zero.2 b]
  exact sup_pow_le _ _ (Nat.le_of_lt_succ (by rify; linarith [Nat.ceil_lt_add_one a, Nat.ceil_lt_add_one b, Nat.le_ceil (δ * u i)]))

variable (X) in
theorem exists_spots : ∀ᶠ a : ℕ in atTop, ∀ (b : ℕ) (δ' δ : ℝ), δ' < δ → δ ≤ 1 → ∃ s : Finset S.Spot, ∀ u : S.ι → ℕ, (∀ i, 0 < u i) →
    ∀ v ≤ b • u, ∀ w ≤ b • u, ∀ f ∈ (X.prod X).deg (a • e.unit u + e.unit v, a • e.unit u + e.unit w),
      (∀ p ∈ s, f ∈ pairIdeal X δ u p) → f ∈ e.thick fun i => ⌈δ' * u i⌉₊ := by
  classical
  obtain ⟨a₀, c, low⟩ := exists_low (Map.id X)
  obtain ⟨a₁, good⟩ := exists_saturated X
  rw [← map_add_atTop_eq_nat 1, eventually_map]
  filter_upwards [eventually_le a₀, eventually_le a₁] with a l₀ l₁ b δ' δ lt le
  obtain ⟨N, big, pos⟩ := ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (3 / (δ - δ'))).and (eventually_gt_atTop 0)).exists
  rw [div_le_iff₀ (by linarith)] at big
  obtain ⟨P, low⟩ := low ((c + 1) * (a + 1 + b) * N)
  rify at pos
  refine ⟨(P ×ˢ .univ).image (Prod.map id fun (m : S.ι → Fin (N + 1)) i => ⟨(m i : ℕ) / N, div_le_one_of_le₀ (G₀ := ℚ) (mod_cast (m i).is_le) (by simp)⟩),
    fun u hu v lv w lw f hf h => ?_⟩
  have ht : (fun i => ⌈δ' * u i⌉₊) ≤ u := fun i => Nat.ceil_le.2 (mul_le_of_le_one_left (by simp) (by linarith))
  have up {c v} (l : c ≤ a • u) : (c + fun i => ⌈δ' * u i⌉₊) ≤ (a + 1) • u + v := le_add_right (succ_nsmul u a ▸ add_le_add l ht)
  simp only [← e.unit_times, ← e.unit_plus] at hf
  refine good _ _ _ (up (l₁ u hu)) (up (l₁ u hu)) f hf (mem_sat.1 ?_)
  let n (i) := ⌈(u i / N : ℝ)⌉₊
  simp only [cross_id, Ideal.map_id] at low
  refine low n (fun i => Nat.ceil_pos.2 (div_pos (mod_cast hu i) pos)) _ _ _ _ (up (v := v) (l₀ u hu)) (e.sub_mem_cone le_rfl) (fun o _ i => ?_) f hf _ le_rfl
    fun o lo => .inr fun q mem D kills s => ⟨_, ball_le_near q n, inferInstance, ?_⟩
  · have : u i ≤ n i * N := by exact_mod_cast (div_le_iff₀ pos).1 (Nat.le_ceil (u i / N : ℝ))
    have : c * ((a + 1) * u i + v i) + ((a + 1) * u i + w i) ≤ (c + 1) * (a + 1 + b) * N * n i := by
      grw [show v i ≤ b * u i from lv i, show w i ≤ b * u i from lw i, this]; exact le_of_eq (by ring)
    simp [Embedded.unit]; zify at this; omega
  have hu' (i) : (0 : ℝ) < u i := mod_cast hu i
  let m (i) := ⌈(o i / u i * N : ℝ)⌉₊ + 1
  have small (i) : (m i + 1 : ℝ) ≤ δ * N := by
    have := Nat.ceil_lt_add_one (a := (o i / u i * N : ℝ)) (by positivity)
    have := (div_lt_iff₀ (hu' i)).2 (Nat.lt_ceil.1 (lo i))
    push_cast [m]; nlinarith
  have := h _ (Finset.mem_image_of_mem _ (Finset.mk_mem_product mem (Finset.mem_univ fun i => ⟨m i, by rify; nlinarith [small i]⟩)))
  replace := pairIdeal_le δ u _ this
  refine along_mem_sat (Map.id X) kills (q := fun i => (q i).1) (H := ball X (fun i => (q i).1) n)
    (n := n) (m := fun i => ⌈((m i / N : ℚ) : ℝ) * u i⌉₊) (fun i => ?_) (by rw [Map.id_ring, Ideal.map_id]) (Ideal.mul_mem_left _ s (sat_mono ?_ this))
  on_goal 2 => refine sup_le_sup le_rfl (Ideal.map_mono (iSup_mono fun i => Ideal.pow_le_pow_right (Nat.ceil_mono ?_)))
  · refine (Nat.ceil_add_natCast (by positivity) _).ge.trans (Nat.ceil_mono ?_)
    push_cast [m]
    grw [← Nat.le_ceil]
    exact le_of_eq (by have := hu' i; field_simp; ring)
  · dsimp only [Prod.map]
    push_cast
    linear_combination (norm := (field_simp; linarith)) (u i / N : ℝ) * small i

def coordsMark (v : X.Coords Qbar) (s : S.ι → ℝ) : S.Mark := fun i => [({f | eval (v.eval ∘ (e.system i).val) f = 0}, s i)]

omit e' in
theorem point_le_core (φ : Map Y X) [φ.Linear] (w : Y.Coords Qbar) (i) :
    pointIdeal X i (fun j => w.eval (φ.ring ((e.system i).val j))) ≤ (Y.core (RingHom.ker w.eval)).comap φ.ring := by
  rw [← Ideal.map_le_iff_le_comap, le_core, Ideal.map_le_iff_le_comap, pointIdeal, Ideal.map_le_iff_le_comap, Ideal.span_le]
  intro f h
  have := comp_aeval_apply (e.system i).val (w.eval.comp φ.alg) f
  rw [aeval_eq_eval] at this
  exact this.trans h.1

omit e e' in
theorem map_point_le {Z : Variety Qbar} {σ : Type} (φ : Map Z X) (ψ : Map Z Y) [φ.Linear] [ψ.Linear] {x : σ → X.A} {y : σ → Y.A} {p q : σ → Qbar}
    (a : ∀ j, φ.ring (x j) = ψ.ring (y j)) (b : ∀ j, p j = q j) (n : ℕ) :
    ((Ideal.span {f | eval p f = 0 ∧ ∃ n, f.IsHomogeneous n}).map (aeval x) ^ n).map φ.ring ≤
      ((Ideal.span {f | eval q f = 0 ∧ ∃ n, f.IsHomogeneous n}).map (aeval y) ^ n).map ψ.ring := by
  change Ideal.map φ.alg _ ≤ Ideal.map ψ.alg _
  rw [Ideal.map_pow, Ideal.map_pow, Ideal.map_mapₐ, Ideal.map_mapₐ, funext b, show φ.alg.comp (aeval x) = ψ.alg.comp (aeval y) from algHom_ext (by simpa using! a)]

theorem exists_points (φ : Map Y X) [φ.Linear] (b : ℝ) {c' c : ℝ} (pos : 0 < c') (lt : c' < c) :
    ∃ P : Finset (Y.Coords Qbar × ((T.prod S).ι → ℝ)), (∀ p ∈ P, 0 ≤ p.2 ∧ ∑ i, p.2 i ≤ c) ∧ ∀ n : ℕ, 0 < n →
      ∀ g : (T.prod S).ι → ℤ, (∀ i, g i ≤ b * n) → ∀ f ∈ (Y.prod X).deg (Embedded.degree g),
      (∀ p ∈ P, f ∈ ((coordsMark (p.1.map ((Map.id Y).pair φ)) p.2).ideal fun _ => n).map (Embedded.reduce (X := Y.prod X))) →
      ∀ x ∈ (Y.prod X).irr, ∃ r : ℕ, x ^ r * f ∈ ((Map.id Y).pair φ).imageIdeal ^ ⌈c' * n⌉₊ := by
  classical
  obtain ⟨a, C, low⟩ := exists_low φ
  obtain ⟨A, ha⟩ := Finite.exists_le a
  obtain ⟨M, size⟩ : ∃ M : ℕ, ∀ (v : S.ι → ℕ) (m : ℕ), (∀ l, v l ≤ m) → ∀ i, |e'.degree.symm (φ.deg (e.unit v)) i| ≤ M * m := by
    refine (Finite.exists_le fun i => ∑ l, (e'.degree.symm (φ.deg (e.unit (Pi.single l 1))) i).natAbs).imp fun M h v m l i => ?_
    rw [show e.unit v = ∑ l, v l • e.unit (Pi.single l 1) from (congrArg e.unitHom (pi_eq_sum_univ' v)).trans (by simp only [map_sum, map_nsmul]; rfl)]
    simp only [map_sum, map_nsmul, Finset.sum_apply]
    grw [Finset.abs_sum_le_sum_abs, ← h i]
    rw [Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => by simp [mul_comm _ (m : ℤ)]; gcongr; exact l j
  let r := Fintype.card T.ι + 1
  obtain ⟨N, big, hN⟩ := ((tendsto_natCast_atTop_atTop.eventually_ge_atTop ((Fintype.card T.ι + Fintype.card S.ι * (r + 1)) / (c - c'))).and (eventually_gt_atTop 0)).exists
  rw [div_le_iff₀ (by linarith)] at big
  rify at hN
  let B := A + ⌈c'⌉₊ + ⌈b⌉₊
  obtain ⟨P, low⟩ := low ((C * M + 1 + M) * B * N)
  refine ⟨{p ∈ (P ×ˢ Fintype.piFinset fun _ => .Iic ⌊c * N⌋₊).image (Prod.map (ofCoords Y) fun (m : (T.prod S).ι → ℕ) i => (m i / N : ℝ)) | _},
    fun _ m => (Finset.mem_filter.1 m).2, fun n hn g le f hf h => mem_sat.1 ?_⟩
  have hn' : (0 : ℝ) < n := mod_cast hn
  let σ := (X.snd Y).pair (X.fst Y)
  let τ := (Y.snd X).pair (Y.fst X)
  let I := ((Map.id Y).pair φ).imageIdeal.comap (τ.ring.comp (cross φ).ring)
  have diag (i) : e.diag i ≤ I := Ideal.span_le.2 <| Set.range_subset_iff.2 fun j =>
    (Map.mem_imageIdeal _ (τ.map_mem ((cross φ).map_mem (e.minor_mem i j.1 j.2)))).2 <| by
      simp only [τ, Embedded.minor, map_sub, map_mul, pair_fst, pair_snd, Map.comp_ring, RingHom.comp_apply, Map.id_ring, RingHom.id_apply]; ring
  suffices σ.ring f ∈ sat ((I ^ ⌈c' * n⌉₊).map (cross φ).ring) by
    rw [← show τ.ring (σ.ring f) = f from box_induction (by simp only [σ, τ, map_mul, pair_fst, pair_snd, implies_true]) (fun _ _ a b => by simp only [map_add, a, b]) f]
    exact sat_mono ((Ideal.map_map ..).trans_le (Ideal.map_le_of_le_comap (Ideal.le_comap_pow ..))) (map_mem_sat τ this)
  obtain ⟨ν, hν⟩ := Nat.exists_eq_add_one.2 (Nat.ceil_pos.2 (div_pos hn' hN))
  have ⟨ν₁, ν₂⟩ := (Nat.ceil_eq_iff ν.succ_ne_zero).1 hν
  have ht : ⌈c' * n⌉₊ ≤ ⌈c'⌉₊ * n := Nat.ceil_le.2 (by push_cast; grw [← Nat.le_ceil])
  replace le (i) : g i ≤ B * n := by rify; grw [le i, Nat.le_ceil b]; gcongr; exact le_add_self
  refine low (fun _ => ν + 1) (by simp) (fun _ => ⌈c' * n⌉₊) (fun _ => B * n) (e.degree (g ∘ .inr)) (e'.degree (g ∘ .inl))
    (fun i => by have := ha i; simp only [Pi.add_apply, B]; nlinarith)
    ⟨fun i => (B * n - g (.inr i)).toNat, (congrArg e.degree (funext fun i => by simpa using le _)).trans (map_sub ..)⟩ (fun o l i => ?_) _
    ((X.prod Y).O.mem_of_eq (σ.map_mem hf) (Prod.ext (zero_add _) (add_zero _))) _ (iSup_le fun i => Ideal.pow_right_mono (diag i) _) fun o _ => ?_
  · have x := (abs_le.1 (size (fun _ => B * n) (B * n) (by simp) i)).2
    have y := (abs_le.1 (size o (B * n) (fun j => (l j).trans (ht.trans (by gcongr; omega))) i)).1
    have z : (n : ℤ) ≤ (ν + 1) * N := by exact_mod_cast (div_le_iff₀ hN).1 ν₂
    simp only [map_sub, map_add, map_nsmul, AddEquiv.symm_apply_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Function.comp_apply]
    push_cast [nsmul_eq_mul] at x y ⊢
    linear_combination (C : ℤ) * x + y + le (.inl i) + ((C * M + 1 + M) * B : ℤ) * z
  refine (le_or_gt ⌈c' * n⌉₊ (∑ i, o i)).imp (fun l => le_trans ?_ (Ideal.pow_le_pow_right l)) fun l q mem D kills s => ?_
  · rw [← Finset.prod_pow_eq_pow_sum]; exact Finset.prod_le_prod fun i _ => Ideal.pow_right_mono (diag i) _
  let w := ofCoords Y q
  let m : (T.prod S).ι → ℕ := Sum.elim 1 fun i => ⌈(o i / n * N : ℝ)⌉₊ + r
  have total : ∑ i, (m i : ℝ) ≤ c * N := by
    have x := Finset.sum_le_sum (s := .univ) fun i _ => (Nat.ceil_lt_add_one (a := (o i / n * N : ℝ)) (by positivity)).le
    have y := (div_lt_iff₀ hn').2 (Nat.lt_ceil.1 l)
    refine (Fintype.sum_sum_type _).trans_le ?_
    simp [m, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div] at x y ⊢
    nlinarith
  have := map_mem_sat σ <| (mark_mem_Icc (X := Y.prod X) (fun i => (w.map ((Map.id Y).pair φ)).eval ∘ (Embedded.prod.system i).val) _ _).2 <|
    h (w, fun i => m i / N) <| Finset.mem_filter.2 ⟨Finset.mem_image_of_mem (a := (q, m)) _ (Finset.mk_mem_product mem (Fintype.mem_piFinset.2 fun i =>
      Finset.mem_Iic.2 (Nat.le_floor ((Finset.single_le_sum (f := fun i => (m i : ℝ)) (by simp) (Finset.mem_univ i)).trans total)))),
      fun _ => by dsimp; positivity, by rwa [← Finset.sum_div, div_le_iff₀ hN]⟩
  refine ⟨Y.core (RingHom.ker w.eval) ^ (Fintype.card T.ι * ν + 1) ⊔ ball Y (fun i => (q i).1) fun _ => ν + 1,
    sup_le ((Ideal.pow_right_mono (fun y k => by simpa [show (ofCoords Y q).eval y = 0 from core_le (I := RingHom.ker w.eval) k] using sub_mem_near (X := Y) q y) _).trans
      (iSup_pow_le (fun i => atPoint (e'.system i).val (q i).1) (n := ν + 1) (m := Fintype.card T.ι * ν + 1) (by simp))) (ball_le_near ..), inferInstance,
    along_mem_sat φ kills (n := fun _ => Fintype.card T.ι * ν + 1) (m := fun i => ⌈(m (.inr i) / N * n : ℝ)⌉₊) (q := fun i j => w.eval (φ.ring ((e.system i).val j)))
      (fun i => ?_) (le_sup_of_le_left (Ideal.map_le_of_le_comap (iSup_le fun i => le_trans (Ideal.pow_right_mono ?_ _) (Ideal.le_comap_pow ..))))
      (Ideal.mul_mem_left _ s (sat_mono ?_ this))⟩
  · refine (add_right_comm ..).trans_le (Nat.lt_ceil.2 ?_)
    simp only [m, Sum.elim_inr, r] at ν₁ ⊢; push_cast at ν₁ ⊢
    grw [← Nat.le_ceil, ν₁.le]
    field_simp; nlinarith
  · exact point_le_core φ w i
  rw [Ideal.map_iSup]
  refine iSup_le (Sum.rec (fun i => le_sup_of_le_right (le_trans ?_ (Ideal.map_mono (le_sup_of_le_right (le_iSup _ i)))))
    fun i => le_sup_of_le_left (le_trans ?_ (Ideal.map_mono (le_iSup _ i))))
  · have x (j) : ((Embedded.prod (e := e') (e' := e)).system (.inl i)).val j = (Y.fst X).ring ((e'.system i).val j) := aeval_X ..
    refine (Ideal.map_mono (Ideal.pow_le_pow_right (m := ν + 1) (by simp [m, inv_mul_eq_div, hν]))).trans (map_point_le σ (X.snd Y) (fun j => ?_) (fun j => ?_) _)
    · rw [x, pair_fst]
    · exact (congrArg w.eval ((congrArg ((Map.id Y).pair φ).ring (x j)).trans (pair_fst (.id Y) φ _))).trans (congrFun (ofCoords_system (X := Y) q i) j)
  · have x (j) : ((Embedded.prod (e := e') (e' := e)).system (.inr i)).val j = (Y.snd X).ring ((e.system i).val j) := aeval_X ..
    refine map_point_le σ (X.fst Y) (fun j => ?_) (fun j => ?_) _
    · rw [x, pair_snd]
    · exact congrArg w.eval ((congrArg ((Map.id Y).pair φ).ring (x j)).trans (pair_snd (.id Y) φ _))

end GaussianVarieties.Jets
