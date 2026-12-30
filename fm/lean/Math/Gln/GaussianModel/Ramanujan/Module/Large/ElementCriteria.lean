import Gln.GaussianModel.Ramanujan.Module.Large.AlgebraOverProjectiveSpace
import Gln.GaussianModel.Ramanujan.Pairing.LocallyNull

noncomputable section
namespace RamanujanBound.Axes
open CategoryTheory Limits Function Pairing ZeroObject

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {R : Type} [Ring R] {M N : GrMod 𝒜 (ModuleCat.{0} R)} {a b g : G} {y : B}

variable (M) in
def totPart (a : G) : Tot M →ₗ[R] M.obj a := DirectSum.component R G (fun a => M.obj a) a

section
omit [AddSubgroupClass σ B] [GradedRing 𝒜]

@[simp] theorem totPart_of (m) : totPart M a (Tot.of M a m) = m := DirectSum.component.lof_self ..

theorem totPart_of_ne (h : a ≠ b) (m) : totPart M b (Tot.of M a m) = 0 := DirectSum.of_eq_of_ne (β := fun a => M.obj a) _ _ _ h.symm

omit [DecidableEq G] in
theorem tot_ext {s t : Tot M} (h : ∀ a, totPart M a s = totPart M a t) : s = t := DFinsupp.ext h
end

@[simp] theorem totPart_map (f : M ⟶ N) (t) : totPart N a (Tot.map f t) = f.app a (totPart M a t) := by
  induction t using Tot.induction with
  | add _ _ h h' => simp only [map_add, h, h']
  | of b m => obtain rfl | h := eq_or_ne b a <;> simp [totPart_of_ne, *]

theorem totPart_smul (hy : y ∈ 𝒜 g) (e : g + a = b) (t) : totPart M b (y • t) = M.act a b y (totPart M a t) := by
  subst e
  induction t using Tot.induction with
  | add _ _ h h' => simp only [smul_add, map_add, h, h']
  | of b m => rw [Tot.smul_of M hy rfl]; obtain rfl | h := eq_or_ne b a <;> simp [totPart_of_ne, *]

theorem isZero_iff_tot : IsZero M ↔ ∀ t : Tot M, t = 0 := by
  simp only [GrMod.isZero_iff, ModuleCat.isZero_iff_subsingleton]
  exact ⟨fun _ _ => tot_ext fun _ => Subsingleton.elim .., fun h a => subsingleton_of_forall_eq 0 fun m => (Tot.of_eq_zero M).1 (h _)⟩

theorem exact_iff_tot (S : ShortComplex (GrMod 𝒜 (ModuleCat.{0} R))) : S.Exact ↔ ∀ t, Tot.map S.g t = 0 → ∃ s, Tot.map S.f s = t :=
  ⟨fun h _ e => (Tot.map_exact h).le e, fun h => (GrMod.exact_iff S).2 fun a => (ShortComplex.moduleCat_exact_iff _).2
    fun (m : S.X₂.obj a) (e : S.g.app a m = 0) =>
      have ⟨s, e⟩ := h (Tot.of _ a m) (by simpa)
      ⟨totPart _ a s, show S.f.app a _ = m by simpa using congr(totPart _ a $e)⟩⟩

theorem isIso_of_tot (f : M ⟶ N) (i : ∀ t, Tot.map f t = 0 → t = 0) (s : Surjective (Tot.map f)) : IsIso f :=
  (GrMod.isIso_iff f).2 fun a => (ConcreteCategory.isIso_iff_bijective _).2
    ⟨(injective_iff_map_eq_zero _).2 fun m => by simpa using i (Tot.of _ a m), fun n =>
      have ⟨t, e⟩ := s (Tot.of _ a n); ⟨totPart _ a t, by simpa using congr(totPart _ a $e)⟩⟩

theorem inverts_iff (hy : y ∈ 𝒜 g) : Inverts g y M ↔ Bijective fun t : Tot M => y • t := by
  simp only [Inverts, ConcreteCategory.isIso_iff_bijective]
  refine ⟨fun h => ⟨fun s t e => tot_ext fun a => (h a _ rfl).1 ?_, fun t => ?_⟩,
    fun h a b e => ⟨fun m n w => Tot.of_injective M a (h.1 ?_), fun n => ?_⟩⟩
  · simp only [← totPart_smul hy rfl, e]
  · induction t using Tot.induction with
    | of b n => obtain ⟨m, rfl⟩ := (h _ b (add_sub_cancel g b)).2 n; exact ⟨_, Tot.smul_of M hy (add_sub_cancel g b) m⟩
    | add _ _ a b => obtain ⟨⟨s, rfl⟩, t, rfl⟩ := And.intro a b; exact ⟨_, smul_add ..⟩
  · simp only [Tot.smul_of M hy e, w]
  · obtain ⟨t, w⟩ := h.2 (Tot.of M b n)
    exact ⟨totPart M a t, by simp only [← totPart_smul hy e, w, totPart_of]⟩

theorem Inverts.bijective (h : Inverts g y M) (hy : y ∈ 𝒜 g) (n : ℕ) : Bijective fun t : Tot M => y ^ n • t :=
  smul_iterate (α := Tot M) y n ▸ ((inverts_iff hy).1 h).iterate n

theorem Inverts.eq_zero (h : Inverts g y M) (hy : y ∈ 𝒜 g) (n : ℕ) {t : Tot M} (e : y ^ n • t = 0) : t = 0 := (h.bijective hy n).1 (by simpa)

theorem totPart_smul_of (y : B) (m) : totPart M b (y • Tot.of M a m) = M.act a b y m := by
  induction y using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add _ _ h h' => simp [add_smul, h, h']
  | @homogeneous g y =>
    by_cases e : g + a = b
    · rw [totPart_smul y.2 e, totPart_of]
    · rw [Tot.smul_of M y.2 rfl, totPart_of_ne e, M.act_of_ne y.2 e]; rfl

theorem smul_of_eq_zero {m} : y • Tot.of M a m = 0 ↔ ∀ b, M.act a b y m = 0 :=
  ⟨fun h b => by rw [← totPart_smul_of, h, map_zero], fun h => tot_ext fun b => by rw [totPart_smul_of, h, map_zero]⟩

theorem nilp_iff : nilp R y M ↔ ∀ t : Tot M, ∃ n : ℕ, y ^ n • t = 0 := by
  simp only [nilp, ← smul_of_eq_zero]
  exact ⟨fun h => Tot.induction h fun _ _ => (tors R (Tot M) y).add_mem, fun h _ _ => h _⟩

theorem nilp_of_mem {S : Set B} (c : ∀ s ∈ S, ∀ b, Commute s b) (h : ∀ s ∈ S, nilp R s M) {n : ℕ} (m : y ^ n ∈ Ideal.span S) : nilp R y M := by
  classical
  obtain ⟨T, l, m⟩ := Submodule.mem_span_finite_of_mem_span m
  suffices ∀ U ⊆ T, ∀ t : Tot M, (∀ s ∈ T, s ∉ U → s • t = 0) → ∃ n : ℕ, y ^ n • t = 0 from nilp_iff.2 fun t => this T le_rfl t (by tauto)
  have k {s} (h : s ∈ T) (b : B) (t : Tot M) : s • b • t = b • s • t := by rw [← mul_smul, c s (l h), mul_smul]
  intro U u
  induction U using Finset.induction_on with
  | empty => exact fun t z => ⟨n, (Submodule.span_le (p := (LinearMap.toSpanSingleton B _ t).ker)).2 (fun s h => z s h (by simp)) m⟩
  | insert s U _ ih =>
    obtain ⟨hs, u⟩ := Finset.insert_subset_iff.1 u
    intro t z
    obtain ⟨i, e⟩ := nilp_iff.1 (h s (l hs)) t
    induction i generalizing t with
    | zero => exact ⟨0, by simpa using e⟩
    | succ i ih' =>
      obtain ⟨p, w⟩ := ih' (s • t) (fun v a b => by rw [k a, z v a b, smul_zero]) (by rwa [← mul_smul, ← pow_succ])
      obtain ⟨q, w⟩ := ih u (y ^ p • t) fun v a b => by
        rw [k a]; obtain rfl | n := eq_or_ne v s; exacts [w, by rw [z v a (by simp [n, b]), smul_zero]]
      exact ⟨q + p, by rwa [pow_add, mul_smul]⟩

theorem _root_.RamanujanBound.isSerreClass_of_exact {A : Type*} [Category A] [Abelian A] {P : ObjectProperty A} (z : P 0)
    (ex : ∀ {S : ShortComplex A}, S.Exact → P S.X₁ → P S.X₃ → P S.X₂) : P.IsSerreClass where
  exists_zero := ⟨_, isZero_zero _, z⟩
  prop_of_mono f _ := ex (S := .mk (X₁ := 0) 0 f zero_comp) ((ShortComplex.exact_iff_mono _ rfl).2 ‹_›) z
  prop_of_epi f _ h := ex (S := .mk (X₃ := 0) f 0 comp_zero) ((ShortComplex.exact_iff_epi _ rfl).2 ‹_›) h z
  prop_X₂_of_shortExact h := ex h.exact

instance : (nilp (𝒜 := 𝒜) R y).IsSerreClass :=
  isSerreClass_of_exact (nilp_iff.2 fun _ => ⟨0, isZero_iff_tot.1 (isZero_zero _) _⟩) fun {S} e h h' => nilp_iff.2 fun t => by
    obtain ⟨n, w⟩ := nilp_iff.1 h' (Tot.map S.g t)
    obtain ⟨s, w⟩ := (exact_iff_tot S).1 e (y ^ n • t) (by simpa)
    obtain ⟨k, z⟩ := nilp_iff.1 h s
    exact ⟨k + n, by rw [pow_add, mul_smul, ← w, ← Tot.map_smul, z, map_zero]⟩

instance {r : ℕ} (𝔸 : Axes 𝒜 r) : (𝔸.torsion R).IsSerreClass :=
  isSerreClass_of_exact (fun _ => ObjectProperty.prop_zero _) fun e h h' i => ObjectProperty.prop_X₂_of_exact _ e (h i) (h' i)

end RamanujanBound.Axes
