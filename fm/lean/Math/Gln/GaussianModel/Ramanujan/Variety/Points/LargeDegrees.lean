import Gln.GaussianModel.Ramanujan.Variety.Points.Ample
import Gln.GaussianModel.Ramanujan.Variety.Points.Coherent
import Gln.GaussianModel.Ramanujan.Variety.GradedModules

noncomputable section
namespace RamanujanBound.Variety
open Filter Function
variable {k : Type} [CommRing k] {X : Variety k} {g h : X.G}

theorem Mod.mem_span_deg (M : X.Mod) {ι : Type*} {d : ι → X.G} {v : ι → M} (hv : ∀ i, v i ∈ M.deg (d i)) {m : M} (hm : m ∈ M.deg g)
    (h : m ∈ Submodule.span X.A (.range v)) {V : Submodule k M} (hV : ∀ i, ∀ a ∈ X.deg (g - d i), a • v i ∈ V) : m ∈ V := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h
  rw [← M.proj_of_mem hm, map_finsuppSum]
  exact sum_mem fun i _ => by simpa only [M.proj_smul_right (hv i)] using hV i _ (X.O.proj_mem ..)

theorem Mod.fg_deg_of_span (M : X.Mod) {ι : Type*} [Finite ι] {d : ι → X.G} {v : ι → M} (hv : ∀ i, v i ∈ M.deg (d i))
    (span : ∀ m ∈ M.deg g, m ∈ Submodule.span X.A (.range v)) (h : ∀ i, (X.deg (g - d i)).FG) : (M.deg g).FG := by
  convert Submodule.fg_iSup _ fun i => (h i).map ((LinearMap.toSpanSingleton X.A M (v i)).restrictScalars k)
  exact le_antisymm (fun m hm => M.mem_span_deg hv hm (span m hm) fun i a ha => Submodule.mem_iSup_of_mem i (by exact ⟨a, ha, rfl⟩))
    (iSup_le fun i => Submodule.map_le_iff_le_comap.2 fun a ha => M.smul_mem' ha (hv i))

theorem Mod.fg_deg_of (M : X.Mod) [Module.Finite X.A M] (h : ∀ g, (X.deg g).FG) (g : X.G) : (M.deg g).FG := by
  obtain ⟨n, d, v, hv, e⟩ := M.exists_generators Module.Finite.fg_top
  exact M.fg_deg_of_span hv (by simp [e]) fun _ => h _

theorem Mod.exists_finset_deg (M : X.Mod) [IsNoetherian X.A M] {α : Type*} [PartialOrder α] [WellQuasiOrderedLE α] (D : α → X.G) (S : Set α) :
    ∃ t : Finset α, ↑t ⊆ S ∧ ∀ v ∈ S, ∀ V : Submodule k M,
      (∀ u ∈ t, u ≤ v → ∀ a ∈ X.deg (D v - D u), ∀ m ∈ M.deg (D u), a • m ∈ V) → M.deg (D v) ≤ V := by
  let N (T : Set α) := Submodule.span X.A (⋃ u ∈ T, (M.deg (D u) : Set M))
  have mem {T u m} (hu : u ∈ T) (hm : m ∈ M.deg (D u)) : m ∈ N T := Submodule.subset_span (Set.mem_biUnion hu hm)
  have le {T K} (h : ∀ u ∈ T, ∀ m ∈ M.deg (D u), m ∈ K) : N T ≤ K := Submodule.span_le.2 (Set.iUnion₂_subset h)
  let B := {v ∈ S | ¬ ∀ m ∈ M.deg (D v), m ∈ N (S ∩ .Iio v)}
  have fin : B.Finite := by
    by_contra inf
    let e := Set.Infinite.natEmbedding B inf
    obtain ⟨φ, hφ⟩ := (wellQuasiOrdered_le (α := α)).exists_monotone_subseq fun n => (e n).1
    obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.2 ‹_› ⟨fun n => N (S ∩ .Iio (e (φ n)).1),
      fun i j l => le fun u hu _ => mem ⟨hu.1, lt_of_lt_of_le hu.2 (hφ i j l)⟩⟩
    exact (e (φ n)).2.2 fun m hm => (hn (n + 1) n.le_succ).ge (mem ⟨(e _).2.1, (hφ _ _ n.le_succ).lt_of_ne (by simp [Subtype.val_inj])⟩ hm)
  have key (v) (hv : v ∈ S) : ∀ m ∈ M.deg (D v), m ∈ N (B ∩ .Iic v) := by
    induction v using WellFoundedLT.induction with | _ v ih
    by_cases c : ∀ m ∈ M.deg (D v), m ∈ N (S ∩ .Iio v)
    · refine fun m hm => le (fun u hu m hm => le (fun w hw _ => mem ?_) (ih u hu.2 hu.1 m hm)) (c m hm)
      exact ⟨hw.1, le_trans hw.2 (le_of_lt hu.2)⟩
    · exact fun m => mem ⟨⟨hv, c⟩, le_rfl⟩
  refine ⟨fin.toFinset, fun _ h => (fin.mem_toFinset.1 h).1, fun v hv V H m hm => ?_⟩
  refine M.mem_span_deg (ι := Σ u : ↥(B ∩ .Iic v), M.deg (D u)) (d := fun i => D i.1) (v := fun i => i.2.1) (fun i => i.2.2) hm ?_
    fun i a ha => H _ (fin.mem_toFinset.2 i.1.2.1) i.1.2.2 a ha _ i.2.2
  exact le (fun u hu m hm => Submodule.subset_span (by exact ⟨⟨⟨u, hu⟩, m, hm⟩, rfl⟩)) (key v hv m hm)

variable [X.Projective]

variable (X) in
theorem fg_deg (g : X.G) : (X.deg g).FG := by
  obtain ⟨t, l, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := X.A) (X.deg g : Set X.A)).1 (IsNoetherian.noetherian _)
  exact X.O.fg_deg_of_span (ι := t) (d := fun _ => g) (v := Subtype.val) (fun i => l i.2)
    (fun a ha => by simpa using e.le (Submodule.subset_span ha)) fun _ => by simpa using Projective.fg_zero

theorem Mod.fg_deg (M : X.Mod) [Module.Finite X.A M] (g : X.G) : (M.deg g).FG := M.fg_deg_of X.fg_deg g
instance finite_deg (g : X.G) : Module.Finite k (X.deg g) := Module.Finite.iff_fg.2 (X.fg_deg g)
instance Mod.finite_deg (M : X.Mod) [Module.Finite X.A M] (g : X.G) : Module.Finite k (M.deg g) := Module.Finite.iff_fg.2 (M.fg_deg g)

namespace Polarises
variable (hh : X.Polarises h)
include hh

private theorem cone_aux {ι : Type} [Fintype ι] (d : ι → X.G) : ∃ c : ℕ, ∀ (v : ι → ℕ) (n : ℕ), ∃ r, n ≤ c * (∑ i, v i + r) ∧
    ∀ a ∈ X.deg (∑ i, v i • d i + n • h), a ∈ X.irr.radical ^ r := by
  let D (p : (ι → ℕ) × ℕ) := ∑ i, p.1 i • d i + p.2 • h
  obtain ⟨t, ne, H⟩ := X.O.exists_finset_deg D {0}ᶜ
  obtain ⟨c, pos, hc⟩ : ∃ c, 0 < c ∧ ∀ p ∈ t, p.2 ≤ c := ⟨t.sup Prod.snd + 1, by omega, fun p m => (t.le_sup m).trans (Nat.le_succ _)⟩
  have ex (p : (ι → ℕ) × ℕ) : ∃ r, p.2 ≤ c * (∑ i, p.1 i + r) := ⟨p.2, by nlinarith [Nat.zero_le (c * ∑ i, p.1 i)]⟩
  suffices ∀ p, ∀ a ∈ X.deg (D p), a ∈ X.irr.radical ^ Nat.find (ex p) from ⟨c, fun v n => ⟨_, Nat.find_spec (ex (v, n)), this (v, n)⟩⟩
  intro p
  induction p using WellFoundedLT.induction with | _ p ih
  rcases eq_or_ne p 0 with rfl | n
  · rw [(Nat.find_eq_zero (ex 0)).2 (Nat.zero_le _)]; simp
  refine H p n ((X.irr.radical ^ _).restrictScalars k) fun u hu l a ha b hb => ?_
  obtain ⟨w, rfl⟩ := exists_add_of_le l
  have ha := ih w (lt_add_of_pos_left _ (pos_iff_ne_zero.2 (ne hu))) a (by convert ha using 2; simp [D, add_smul, Finset.sum_add_distrib]; abel)
  obtain ⟨r, hr, hb⟩ : ∃ r, u.2 ≤ c * (∑ i, u.1 i + r) ∧ b ∈ X.irr.radical ^ r := by
    by_cases z : ∑ i, u.1 i = 0
    · have z' : ∀ i, u.1 i = 0 := by simpa using z
      refine ⟨1, by simpa [z] using hc u hu, ?_⟩
      rw [pow_one]
      exact hh.irrelevant (n := u.2) (Nat.pos_of_ne_zero fun e => ne hu (Prod.ext (funext z') e)) (by simpa [D, z'] using hb)
    · exact ⟨0, (hc u hu).trans (Nat.le_mul_of_pos_right _ (by omega)), by simp⟩
  refine Ideal.pow_le_pow_right (Nat.find_min' _ ?_) ((pow_add X.irr.radical _ _).ge (Ideal.mul_mem_mul ha hb))
  simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, Finset.sum_add_distrib]
  linarith [Nat.find_spec (ex w)]

theorem cone_le_pow {ι : Type} [Fintype ι] (d : ι → X.G) : ∃ c : ℕ, ∀ (g : X.G) (r : ℕ), ∃ n₀ : ℕ, ∀ (v : ι → ℕ) (n : ℕ), c * ∑ i, v i + n₀ ≤ n →
    ∀ a ∈ X.deg (g + ∑ i, v i • d i + n • h), a ∈ X.irr ^ r := by
  obtain ⟨c, hc⟩ := cone_aux hh d
  refine ⟨c, fun g r => ?_⟩
  obtain ⟨e, he⟩ := X.irr.exists_radical_pow_le_of_fg (IsNoetherian.noetherian _)
  obtain ⟨t, -, H⟩ := X.O.exists_finset_deg (fun p : (ι → ℕ) × ℕ => g + ∑ i, p.1 i • d i + p.2 • h) .univ
  refine ⟨t.sup Prod.snd + c * (e * r) + 1, fun v n l => H (v, n) trivial ((X.irr ^ r).restrictScalars k) fun u hu le a ha b _ => ?_⟩
  obtain ⟨v, rfl⟩ := exists_add_of_le (show u.1 ≤ v from le.1)
  obtain ⟨n, rfl⟩ := exists_add_of_le (show u.2 ≤ n from le.2)
  obtain ⟨j, hj, m⟩ := hc v n
  refine Ideal.mul_mem_right _ _ (Ideal.pow_right_mono he r ((pow_mul X.irr.radical e r).le (Ideal.pow_le_pow_right ?_ (m a ?_))))
  · simp only [Pi.add_apply, Finset.sum_add_distrib] at l
    exact (Nat.lt_of_mul_lt_mul_left (a := c) (by linarith [t.le_sup (f := Prod.snd) hu, Nat.zero_le (c * ∑ i, u.1 i)])).le
  · convert ha using 2; simp [add_smul, Finset.sum_add_distrib]; abel

theorem eventually_mem_pow (g : X.G) (r : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ a ∈ X.deg (g + n • h), a ∈ X.irr ^ r := by
  obtain ⟨c, H⟩ := hh.cone_le_pow (ι := Empty) 0
  simpa using H g r

theorem eventually_mem (M : X.Mod) [Module.Finite X.A M] {S : Submodule X.A M} (null : X.Null (M ⧸ S)) (g : X.G) :
    ∀ᶠ n : ℕ in atTop, ∀ m ∈ M.deg (g + n • h), m ∈ S := by
  obtain ⟨r, hr⟩ := null.exists_pow
  obtain ⟨_, d, v, hv, e⟩ := M.exists_generators Module.Finite.fg_top
  filter_upwards [eventually_all.2 fun i => hh.eventually_mem_pow (g - d i) r] with n H m hm
  exact M.mem_span_deg hv hm (by simp [e]) (V := S.restrictScalars k) fun i a ha =>
    (Submodule.Quotient.mk_eq_zero S).1 (Module.mem_annihilator.1 (hr (H i a (by rwa [sub_add_eq_add_sub]))) (S.mkQ (v i)))

theorem eventually_eq_bot (M : X.Mod) [Module.Finite X.A M] (null : X.Null M) (g : X.G) : ∀ᶠ n : ℕ in atTop, M.deg (g + n • h) = ⊥ :=
  (hh.eventually_mem M (null.quot ⊥) g).mono fun _ => (Submodule.eq_bot_iff _).2

theorem eventually_torsion (M : X.Mod) [Module.Finite X.A M] (g : X.G) : ∀ᶠ n : ℕ in atTop, ∀ m ∈ M.deg (g + n • h), m ∈ X.torsion M → m = 0 :=
  (hh.eventually_eq_bot (M.sub (X.torsion M)) (null_submodule.2 le_rfl) g).mono fun _ e m hm t =>
    congrArg Subtype.val ((Submodule.eq_bot_iff _).1 e ⟨m, t⟩ hm)

theorem cone_irrelevant {ι : Type} [Fintype ι] (d : ι → X.G) : ∃ c : ℕ, ∀ (v : ι → ℕ) (n : ℕ), c * ∑ i, v i < n →
    ∀ a ∈ X.deg (∑ i, v i • d i + n • h), a ∈ X.irr.radical :=
  (cone_aux hh d).imp fun c H v n l a ha => (H v n).elim fun r e => Ideal.pow_le_self (by rintro rfl; exact l.not_ge e.1) (e.2 a ha)

theorem eventually (g : X.G) : ∀ᶠ n : ℕ in atTop, X.Polarises (g + n • h) := by
  obtain ⟨c, H⟩ := hh.cone_irrelevant fun _ : Unit => g
  filter_upwards [hh.ample.eventually g, eventually_gt_atTop c] with n ample l
  exact ⟨ample, fun {m a} p ha => H (fun _ => m) (m * n) (by simp; nlinarith) a (by simpa [mul_smul] using ha)⟩

theorem eventually_smul (M : X.Mod) [Module.Finite X.A M] {ι : Type*} [Fintype ι] {s : ι → X.Form} (hs : ∀ x : X.Point, ∃ i, (s i).val ∉ x.ideal) (g : X.G) :
    ∀ᶠ n : ℕ in atTop, ∀ m ∈ M.deg (g + n • h), ∃ v : ι → M, (∀ i, v i ∈ M.deg (g + n • h - (s i).deg)) ∧ ∑ i, (s i).val • v i = m := by
  classical
  let f : (ι → M) →ₗ[X.A] M := ∑ i, (s i).val • LinearMap.proj i
  have : X.Null (M ⧸ f.range) := (Submodule.mkQ_surjective _).forall.2 fun m => mem_torsion_iff_forms.2 fun x => (hs x).elim fun i n =>
    ⟨s i, n, (Submodule.Quotient.mk_eq_zero _ (x := (s i).val • m)).2 ⟨Pi.single i m, by simp [f, Pi.single_apply]⟩⟩
  filter_upwards [hh.eventually_mem M this g] with n H m hm
  obtain ⟨v, rfl⟩ := H m hm
  refine ⟨fun i => M.proj _ (v i), fun _ => M.proj_mem .., ?_⟩
  rw [← M.proj_of_mem hm]
  simp [f, M.proj_smul (s _).mem]

theorem eventually_le_smul (M : X.Mod) [Module.Finite X.A M] (hg : X.Generated g) (g' : X.G) :
    ∀ᶠ n : ℕ in atTop, M.deg (g + g' + n • h) ≤ X.deg g • M.deg (g' + n • h) := by
  obtain ⟨_, s, hs, l⟩ := hg.exists_forms
  filter_upwards [hh.eventually_smul M ((irr_le_radical_span fun i => ⟨g, s i, hs i⟩).1 l) (g + g')] with n H m hm
  obtain ⟨v, hv, rfl⟩ := H m hm
  exact sum_mem fun i _ => Submodule.smul_mem_smul (hs i) (by simpa [add_assoc] using hv i)

theorem exists_smul_deg (M : X.Mod) [Module.Finite X.A M] (g g' : X.G) :
    ∃ n₀ : ℕ, ∀ m ≥ n₀, ∀ n ≥ n₀, X.deg (g + m • h) • M.deg (g' + n • h) = M.deg (g + g' + (m + n) • h) := by
  obtain ⟨d, hd, pos⟩ := (hh.ample.generated.and (eventually_gt_atTop 0)).exists
  obtain ⟨m₀, gen⟩ := eventually_atTop.1 (hh.ample.eventually_generated g)
  obtain ⟨n₀, H⟩ := eventually_atTop.1 ((hh.eventually_le_smul M hd (g + g')).and
    ((Finset.Ico m₀ (m₀ + d)).eventually_all.2 fun m l => hh.eventually_le_smul M (gen m (Finset.mem_Ico.1 l).1) g'))
  refine ⟨m₀ + n₀, fun m hm n hn => le_antisymm (Submodule.smul_le.2 fun a ha v hv => M.smul_mem' ha hv (by module)) ?_⟩
  replace hm : m₀ ≤ m := by omega
  induction m using Nat.strong_induction_on with | _ m ih
  by_cases c : m < m₀ + d
  · exact le_trans (congrArg M.deg (by module)).le ((H n (by omega)).2 m (Finset.mem_Ico.2 ⟨hm, c⟩))
  obtain ⟨m, rfl⟩ := exists_add_of_le (show d ≤ m by omega)
  refine le_trans (congrArg M.deg (by module)).le ((H (m + n) (by omega)).1.trans (Submodule.smul_le.2 fun a ha v hv => ?_))
  refine Submodule.smul_induction_on (ih m (by omega) (by omega) hv) (fun b hb w hw => ?_) fun _ _ p q => by simpa using add_mem p q
  rw [← mul_smul]
  exact Submodule.smul_mem_smul (X.mul_mem ha hb (by module)) hw

theorem exists_mul_deg : ∃ n₀ : ℕ, ∀ m ≥ n₀, ∀ n ≥ n₀, X.deg (m • h) * X.deg (n • h) = X.deg ((m + n) • h) := by
  simpa using hh.exists_smul_deg X.O 0 0

theorem eventually_pow_deg : ∀ᶠ n : ℕ in atTop, ∀ r ≠ 0, X.deg (n • h) ^ r = X.deg (r • n • h) := by
  obtain ⟨n₀, H⟩ := hh.exists_mul_deg
  filter_upwards [eventually_ge_atTop n₀] with n l r hr
  replace hr : 1 ≤ r := by omega
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ r hr ih => rw [pow_succ, ih, ← mul_smul, H _ (by nlinarith) _ l]; congr 1; module

end Polarises

theorem Ample.polarises (hh : X.Ample h) (t : X.torsion X.A ≤ X.irr.radical) : X.Polarises h := by
  refine ⟨hh, fun {n a} pos ha => ?_⟩
  obtain ⟨l, pol, gen⟩ := X.exists_polarises_generated
  obtain ⟨N, hN⟩ := ((hh.nsmul pos.ne').eventually_generated (-l)).exists
  obtain ⟨m, h₁, h₂⟩ := ((pol.eventually_le_smul X.O hN l).and (pol.eventually_le_smul X.O gen 0)).exists
  let W : Ideal X.A := .span (X.deg (m • l))
  have step : W ≤ Submodule.comap (LinearMap.lsmul X.A X.A (a ^ N)) (X.irr.radical • W) := Ideal.span_le.2 fun w hw => by
    refine (h₁.trans (Submodule.smul_le.2 fun b _ v hv => ?_) : _ ≤ (X.irr.radical • W).restrictScalars k) (X.mul_mem (X.pow_mem ha N) hw)
    refine (X.irr.radical • W).smul_mem b ((h₂.trans (Submodule.smul_le.2 fun c hc u hu => ?_) : _ ≤ (X.irr.radical • W).restrictScalars k) (by simpa using hv))
    exact Submodule.smul_mem_smul (N := W) (pol.mem_radical hc) (Ideal.subset_span (by simpa using hu))
  obtain ⟨p, monic, -, coeff, z⟩ := LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero X.A
    (algebraMap X.A (Module.End X.A W) (a ^ N)) X.irr.radical (by rintro _ ⟨w, rfl⟩; exact (Submodule.mem_smul_top_iff ..).2 (step w.2))
  rw [Polynomial.aeval_algebraMap_apply] at z
  have : p.eval (a ^ N) ∈ X.irr.radical := t <| mem_torsion_iff_forms.2 fun x => (gen.nsmul m x).elim fun w hw =>
    ⟨⟨_, w, hw.1⟩, hw.2, (mul_comm ..).trans (congrArg Subtype.val (LinearMap.congr_fun z ⟨w, Ideal.subset_span hw.1⟩))⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, monic.coeff_natDegree, one_mul, Ideal.add_mem_iff_right _ (sum_mem fun i hi =>
    Ideal.mul_mem_right _ _ (Ideal.pow_le_self (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi)) (coeff i)))] at this
  exact Ideal.mem_radical_of_pow_mem (Ideal.mem_radical_of_pow_mem this)

end RamanujanBound.Variety
