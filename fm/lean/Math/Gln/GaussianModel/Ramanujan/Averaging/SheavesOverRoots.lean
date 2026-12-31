import Gln.GaussianModel.Ramanujan.Averaging.Edge.GradedExtension
import Gln.GaussianModel.Ramanujan.Averaging.DescentVariety.Basic

namespace RamanujanBound.Average

open CategoryTheory Limits Variety Polynomial Function

variable {k K : Type} [Field k] [Field K] {X : Variety k} {C D : Type} [SmallCategory C] [Abelian C] [Linear K C] [SmallCategory D] [Abelian D]
  [Linear K D] {l : X.System (Fin 2)} {q : K[X]} {M : X.Sheaf C}

theorem map_aeval (G : C ⥤ D) [G.Additive] [G.Linear K] {A : C} (t : End A) : G.map (aeval t q) = aeval (A := End _) (G.map t) q :=
  (aeval_algHom_apply (AlgHom.ofLinearMap (A := End A) (B := End _) (G.mapLinearMap K) (G.map_id _) fun _ _ => G.map_comp ..) t q).symm

theorem onRoots_map (G : C ⥤ D) [G.Additive] [G.Linear K] [G.Faithful] [G.ReflectsIsomorphisms] : OnRoots l q (M.map G) ↔ OnRoots l q M := by
  refine forall_congr' fun b => ⟨fun ⟨(i : IsIso (G.map _)), t, e, z⟩ => ?_, fun ⟨_, t, e, z⟩ =>
    ⟨G.map_isIso _, G.map t, (G.map_comp ..).symm.trans (G.congr_map e), by rw [← map_aeval, z]; exact G.map_zero ..⟩⟩
  have := isIso_of_reflects_iso (M.act b (b + l.deg) (l.val 0)) G
  refine ⟨this, M.act _ _ (l.val 1) ≫ inv (M.act b (b + l.deg) (l.val 0)), by simp [IsCoord], G.map_eq_zero_iff.1 ((map_aeval ..).trans ?_)⟩
  refine .trans (congrArg (aeval (A := End (G.obj (M.obj b))) · q) (?_ : G.map _ = _)) z
  rw [G.map_comp, G.map_inv, IsIso.comp_inv_eq]; exact e.symm

theorem onRoots_sub {c : K} : OnRoots l (.X - .C c) M ↔ ∀ b, IsIso (M.act b (b + l.deg) (l.val 0)) ∧ IsCoord l M (c • 𝟙 (M.obj b)) := by
  simp only [OnRoots, map_sub, aeval_X, aeval_C, sub_eq_zero, exists_eq_right]; rfl

theorem IsCoord.aeval_act {a b} {t : End (M.obj a)} (h : IsCoord l M t) : aeval t q ≫ M.act a b (l.val 0 ^ q.natDegree) =
    ∑ i ∈ .range (q.natDegree + 1), q.coeff i • M.act a b (l.val 0 ^ (q.natDegree - i) * l.val 1 ^ i) := by
  have step (y) : t ≫ M.act a b (y * l.val 0) = M.act a b (y * l.val 1) := by
    have e (i) := M.act_comp (a := a) (b := a + l.deg) (x := l.val i) (by simpa using l.mem i) b y
    rw [← e, ← e, ← h, Category.assoc]
  have pow (i : ℕ) (y) : (t ^ i) ≫ M.act a b (y * l.val 0 ^ i) = M.act a b (y * l.val 1 ^ i) := by
    induction i generalizing y with
    | zero => simp
    | succ i ih => rw [pow_succ' t, CategoryTheory.End.mul_def, Category.assoc, pow_succ, ← mul_assoc, step, mul_right_comm, ih, mul_assoc, ← pow_succ']
  rw [aeval_eq_sum_range]
  refine (Preadditive.sum_comp ..).trans (Finset.sum_congr rfl fun i m => ?_)
  rw [← pow, pow_sub_mul_pow _ (Finset.mem_range_succ_iff.1 m)]; exact Linear.smul_comp ..

variable [IsNoetherianRing X.A]

theorem saturated_chart {M : Type} [AddCommGroup M] [Module X.A M] (sat : X.SaturatedOn .univ M) {x : X.A} (bij : Bijective fun m : M => x • m) :
    X.SaturatedOn {y | x ∉ y.ideal} M := by
  have key {ι : Type} {s : ι → X.Form} (a : X.Avoids {y | x ∉ y.ideal} s) (V : Ideal X.A) (mem : ∀ i, (s i).val ∈ V) (cancel : ∀ t, x * t ∈ V → t ∈ V) :
      X.Avoids .univ fun t : {t : X.Form // t.val ∈ V} => t.1 := fun y _ => by
    obtain ⟨t, i, o⟩ := exists_form y.relevant
    obtain ⟨n, h⟩ := zeros_subset_iff (I := .span (.range fun i => (s i).val)) (J := .span {x}).1 (fun z m => (Ideal.span_singleton_le_iff_mem _).2 <|
      by_contra fun n => let ⟨i, h⟩ := a z n; h (m (Ideal.subset_span ⟨i, rfl⟩))) (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self x) i)
    have pow (j : ℕ) (u) : x ^ j * u ∈ V → u ∈ V := j.rec (by simp) fun j ih m => ih (cancel _ (by rwa [← mul_assoc, ← pow_succ']))
    exact ⟨⟨t ^ n, pow n _ (mul_pow x t.val n ▸ Ideal.span_le.2 (Set.range_subset_iff.2 mem) h)⟩, mt (y.isPrime.mem_of_pow_mem n) o⟩
  have inj {ι : Type} {s : ι → X.Form} (a : X.Avoids {y | x ∉ y.ideal} s) {m n : M} (e : ∀ i, (s i).val • m = (s i).val • n) : m = n :=
    sat.cancel (key a (LinearMap.eqLocus (LinearMap.toSpanSingleton X.A M m) (.toSpanSingleton X.A M n)) e
      fun t h => bij.1 (by simpa [mul_smul] using h)) (·.2)
  refine ⟨fun h => ?_, fun s m a e => ?_⟩
  · choose s o z using fun y : {y : X.Point | x ∉ y.ideal} => h y y.2
    exact inj (s := s) (fun y n => ⟨⟨y, n⟩, o ⟨y, n⟩⟩) (by simp [z])
  have av := key a ⟨⟨⟨{t | ∃ w, ∀ i, (s i).val • w = t • m i}, fun ⟨u, a⟩ ⟨v, b⟩ => ⟨u + v, by simp [a, b, add_smul]⟩⟩, 0, by simp⟩,
    fun c _ ⟨u, a⟩ => ⟨c • u, fun i => by rw [smul_comm, a, smul_assoc]⟩⟩ (fun j => ⟨m j, (e · j)⟩) fun t ⟨u, h⟩ => by
    obtain ⟨w, rfl⟩ := bij.2 u
    exact ⟨w, fun i => bij.1 ((smul_comm ..).trans ((h i).trans (mul_smul ..)))⟩
  obtain ⟨n, h⟩ := sat.glue' _ (·.2.choose) av fun t u => inj a fun i => by
    rw [smul_comm, u.2.choose_spec, smul_comm (s i).val, t.2.choose_spec, smul_comm]
  exact ⟨n, fun i => sat.cancel av fun t => by rw [smul_comm, h, t.2.choose_spec]⟩

variable (l q M) in
structure Rooted : Prop where
  saturated : X.SaturatedOn {y | l.val 0 ∉ y.ideal} M.el
  kills (a b) : ∑ i ∈ .range (q.natDegree + 1), q.coeff i • M.act a b (l.val 0 ^ (q.natDegree - i) * l.val 1 ^ i) = 0

theorem OnRoots.rooted (h : OnRoots l q M) (sat : X.SaturatedOn .univ M.el) : Rooted l q M := by
  refine ⟨saturated_chart sat ⟨(injective_iff_map_eq_zero (LinearMap.lsmul X.A M.el _)).2 fun m (z : l.val 0 • m = 0) => GrMod.part_ext _ _ fun a => ?_, fun m => ?_⟩,
    fun a b => let ⟨_, _, e, z⟩ := h a; by rw [← e.aeval_act, z]; exact zero_comp⟩
  · have i := (h a).1
    have := M.el.proj_add_smul (l.mem 0) a m
    rw [z, map_zero, ← M.of_part, M.smul_of _ (l.mem 0) (add_comm ..), eq_comm, M.of_eq_zero] at this
    exact (ModuleCat.mono_iff_injective ((FreydMitchellEmbedding C).map (M.act a (a + l.deg) (l.val 0)))).1 inferInstance (by simpa)
  induction m using GrMod.mod_induction with
  | add _ _ a b => obtain ⟨u, rfl⟩ := a; obtain ⟨v, rfl⟩ := b; exact ⟨u + v, smul_add ..⟩
  | of b m =>
    obtain ⟨a, rfl⟩ := add_right_surjective l.deg b
    have i := (h a).1
    obtain ⟨m, rfl⟩ := (ModuleCat.epi_iff_surjective ((FreydMitchellEmbedding C).map (M.act a (a + l.deg) (l.val 0)))).1 inferInstance m
    exact ⟨_, M.smul_of _ (l.mem 0) (add_comm ..) m⟩

theorem Rooted.onRoots (h : Rooted l q M) : OnRoots l q M := fun a => by
  have iso (n : ℕ) : IsIso (M.act a (a + n • l.deg) (l.val 0 ^ n)) := Stage.isIso_act (by simpa using X.pow_mem (l.mem 0) n)
    (Stage.bijective_smul h.saturated (l.form 0 ^ n) fun y o m => (o (y.isPrime.mem_of_pow_mem n m)).elim)
  have one := iso 1
  rw [one_smul, pow_one] at one
  have e : IsCoord l M (M.act _ _ (l.val 1) ≫ inv (M.act a (a + l.deg) (l.val 0))) := by simp [IsCoord]
  exact ⟨one, _, e, zero_of_comp_mono _ ((e.aeval_act (b := a + q.natDegree • l.deg)).trans (h.kills ..))⟩

end RamanujanBound.Average
