import Gln.GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.Lemmas
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.Main

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter MeasureTheory Cuts
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H]
  {R : ℕ} {t u : ℝ} {f f' : σ → P → Cl} {A : σ → (P → Cl) → P → Cl}

def SizeLe (f : σ → P → Cl) (R : ℕ) (t : ℝ) : Prop := ∀ᶠ i in σ.𝒰, ∀ z ∈ region P R, ‖f i z‖₊ ≤ size t i

theorem SizeLe.mono (h : SizeLe f R t) (l : t ≤ u) : SizeLe f R u := Eventually.mono h fun _ h z m => (h z m).trans (size_mono l)

theorem SizeLe.mul (h : SizeLe f R t) (k : SizeLe f' R u) : SizeLe (fun i z => f i z * f' i z) R (t + u) := by
  filter_upwards [h, k] with i h k z m; grw [nnnorm_mul, h z m, k z m, size_add]

theorem IsOper.exists_sizeLe (o : IsOper A) (R) : ∃ R' c, ∀ (f : σ → P → Cl) t, (∀ i, IsFn ⊥ (f i)) → SizeLe f R' (t - c) →
    SizeLe (fun i => A i (f i)) R t := by
  obtain ⟨⟨𝕜, l⟩, R', c, b⟩ := And.intro o.linear (o.le R)
  refine ⟨R', 1 + c, fun f t k h => ?_⟩
  filter_upwards [l, b, h, const_le_size ℓ one_pos] with i l b h e z m
  grw [(l 𝕜 le_rfl).le_mul (fun f k => b 𝕜 f k z m) ⟨(k i).mono bot_le, h⟩, e]; simp [← size_add]

variable (σ P H) in
structure Terms where
  α : Type
  Z : α → Set H
  f : α → σ → P → Cl
  measurable (a) : MeasurableSet (Z a)
  isFn (a i) : IsFn ⊥ (f a i)
  isMult (a) : IsMult (f a)
  small {C} (R t) : IsCompact C → ∀ᶠ a in cofinite, (Z a ∩ C).Nonempty → SizeLe (f a) R t

namespace Terms

variable (Q Q' : Terms σ P H) (L : Cuts K P H) {Y : Set H} {ρ τ : σ → P → ℝ≥0}

theorem isScalar : IsScalar Q.Z Q.f := ⟨Q.measurable, Q.isMult, ⟨⊥, fun a => .of_forall (Q.isFn a)⟩, Q.small⟩

def op : L.End := L.scalar Q.Z Q.f

def IsBoundedByWeight (ρ : σ → P → ℝ≥0) : Prop := ∀ a R, ∀ᶠ i in σ.𝒰, ∀ z ∈ region P R, ‖Q.f a i z‖₊ ≤ ρ i z

theorem exists_sizeLe {C} (c : IsCompact C) (R) : ∃ t, ∀ a, (Q.Z a ∩ C).Nonempty → SizeLe (Q.f a) R t := by
  have k (a) : ∀ᶠ t in atTop, SizeLe (Q.f a) R t := let ⟨t, h⟩ := (Q.isMult a).le R; (eventually_ge_atTop t).mono fun _ => SizeLe.mono h
  obtain ⟨t, p, h⟩ := ((eventually_ge_atTop 0).and ((eventually_cofinite.1 (Q.small R 0 c)).eventually_all.2 fun a _ => k a)).exists
  exact ⟨t, fun a n => by_contra fun e => e (h a fun k => e ((k n).mono p))⟩

@[reducible] def single (m : MeasurableSet Y) (h : IsMult f) (k : ∀ i, IsFn ⊥ (f i)) : Terms σ P H :=
  ⟨Unit, fun _ => Y, fun _ => f, fun _ => m, fun _ => k, fun _ => h, by simp⟩

@[reducible] def one : Terms σ P H := single .univ (.const 1) fun _ => isFn_one

@[reducible] def mul : Terms σ P H where
  α := Q.α × Q'.α
  Z a := Q.Z a.1 ∩ Q'.Z a.2
  f a i z := Q.f a.1 i z * Q'.f a.2 i z
  measurable _ := (Q.measurable _).inter (Q'.measurable _)
  isFn _ _ := (Q.isFn _ _).mul (Q'.isFn _ _)
  isMult _ := (Q.isMult _).mul (Q'.isMult _)
  small R t c := by
    obtain ⟨⟨u, h⟩, v, k⟩ := And.intro (Q.exists_sizeLe c R) (Q'.exists_sizeLe c R)
    rw [← coprod_cofinite]
    refine mem_coprod_iff.2 ⟨⟨_, Q.small R (t - v) c, ?_⟩, _, Q'.small R (t - u) c, ?_⟩ <;> rintro a s ⟨g, ⟨x, y⟩, z⟩
    exacts [((s ⟨g, x, z⟩).mul (k _ ⟨g, y, z⟩)).mono (by simp), ((h _ ⟨g, x, z⟩).mul (s ⟨g, y, z⟩)).mono (by simp)]

def pow : ℕ → Terms σ P H
  | 0 => one
  | n + 1 => Q.mul (pow n)

@[reducible] def map (o : IsOper A) (l : ∀ i, IsLinear ⊥ (A i)) : Terms σ P H :=
  { Q with
    f a i := A i (Q.f a i)
    isFn _ i := (l i).isFn (Q.isFn _ _)
    isMult a := o.isMult (Q.isMult a)
    small R t c := let ⟨R', u, h⟩ := o.exists_sizeLe R; (Q.small R' (t - u) c).mono fun a s n => h _ t (Q.isFn a) (s n) }

@[reducible] def eval {ι : Type} [Fintype ι] (b : ι) : Terms σ (ι → P) (ι → H) :=
  haveI h := Q.isScalar.comap (continuous_apply b) (measurable_pi_apply b) (isFn_apply (A := fun _ => P) b)
  ⟨Q.α, fun a => Function.eval b ⁻¹' Q.Z a, fun a i z => Q.f a i (z b), h.measurable, fun a i => (Q.isFn a i).comp (isFn_apply b), h.isMult, h.small⟩

variable {Q Q'} in
theorem IsBoundedByWeight.mul (h : Q.IsBoundedByWeight ρ) (k : Q'.IsBoundedByWeight τ) : (Q.mul Q').IsBoundedByWeight fun i z => ρ i z * τ i z := fun a R => by
  filter_upwards [h a.1 R, k a.2 R] with i h k z m; grw [nnnorm_mul, h z m, k z m]

variable {Q} in
theorem IsBoundedByWeight.mono (h : Q.IsBoundedByWeight ρ) (l : ∀ᶠ i in σ.𝒰, ∀ z, ρ i z ≤ τ i z) : Q.IsBoundedByWeight τ := fun a R => by
  filter_upwards [h a R, l] with i h l z m using (h z m).trans (l z)

section
variable [OpensMeasurableSpace H]

theorem hasSum (s : L.Fun) : HasSum (fun a => L.only (Q.Z a) (L.mul (Q.f a) s)) (Q.op L s) := Q.isScalar.hasSum s

theorem commute : Commute (Q.op L) (Q'.op L) := Q.isScalar.commute Q'.isScalar

theorem op_one (s) : (one : Terms σ P H).op L s = L.only .univ s :=
  ((hasSum one L s).unique (hasSum_unique _)).trans (congrArg _ (LinearMap.congr_fun Jets.mul_one' s))

theorem op_mul (s) : (Q.mul Q').op L s = Q.op L (Q'.op L s) := by
  refine (((Q.mul Q').hasSum L s).prod_fiberwise fun a => ?_).unique (Q.hasSum L _)
  convert ((Q'.hasSum L s).map _ (Jets.continuous_mul (Q.isMult a))).map _ (continuous_only (Q.Z a)) using 2 with b
  simp only [Function.comp]
  rw [← only_mul _ (Q.isMult a), only_only (Q.measurable a) (Q'.measurable b)]
  exact congrArg _ (LinearMap.congr_fun (Jets.mul_mul (Q.isMult a) (Q'.isMult b)) s)

end

variable [Group Γ] [MulAction Γ P] [MulAction Γ H] {j j' j'' : Cocycle σ P Γ} {Q Q'}

def In (Q : Terms σ P H) (j : Cocycle σ P Γ) : Prop := j.Permutes Q.Z Q.f

theorem in_one : (one : Terms σ P H).In (1 : Cocycle σ P Γ) := fun _ => ⟨.refl _, by simp⟩

theorem In.same (h : Q.In j) (e : j.Same j') : Q.In j' := fun γ =>
  (h γ).imp fun _ h a => ⟨(h a).1, by filter_upwards [(h a).2, e γ] with i h e using e ▸ h⟩

theorem In.mul (h : Q.In j) (k : Q'.In j') : (Q.mul Q').In (j * j') := fun γ => by
  obtain ⟨⟨e, h⟩, e', k⟩ := And.intro (h γ) (k γ)
  refine ⟨e.prodCongr e', fun a => ⟨by simp [(h _).1, (k _).1, Set.smul_set_inter], ?_⟩⟩
  filter_upwards [(h a.1).2, (k a.2).2] with i h k z
  simp [h, k, mul_mul_mul_comm]

theorem In.eval {ι : Type} [Fintype ι] (h : Q.In j) (b : ι) : (Q.eval b).In (.eval (fun _ => P) (fun _ => Γ) b j) := fun γ =>
  (h (γ b)).imp fun _ h a => ⟨by ext; simp [(h a).1, Set.mem_smul_set_iff_inv_smul_mem], (h a).2.mono fun _ h _ => h _⟩

variable [IsFoliation P Γ H]

def Decays (Q : Terms σ P H) (j : Cocycle σ P Γ) : Prop :=
  (∃ C, IsCompact C ∧ ∀ a, Q.Z a ⊆ C) ∧ ∃ τ, Q.IsBoundedByWeight τ ∧ j.Decays fun i (_ : H) => τ i

@[reducible] def Decays.series (d : Q.Decays j) : Terms σ P H :=
  haveI := IsFoliation.leafAction (P := P) (Γ := Γ) (H := H)
  { α := Γ × Q.α
    Z a := a.1 • Q.Z a.2
    f a := j.orbit (Q.f a.2) a.1
    measurable a := by lamination_instances P Γ H; exact (Q.measurable _).const_smul _
    isFn _ _ := (j.isFn _ _).mul ((Q.isFn _ _).comp (LeafAction.isFn _))
    isMult _ := (Q.isMult _).orbit ..
    small {C} R t c := by
      obtain ⟨⟨D, d, l⟩, τ, b, k⟩ := d
      have h (γ : Γ) : ∀ᶠ a in cofinite, (γ • Q.Z a ∩ C).Nonempty → SizeLe (j.orbit (Q.f a) γ) R t := by
        obtain ⟨R', u, h⟩ := (j.isOper_act γ).exists_sizeLe R
        exact (Q.small R' (t - u) d).mono fun a s ⟨_, ⟨g, m, _⟩, _⟩ => h _ t (Q.isFn a) (s ⟨g, m, l a m⟩)
      refine eventually_cofinite.2 (((eventually_cofinite.1 (k.small R t (c.union d))).biUnion fun γ _ =>
        (eventually_cofinite.1 (h γ)).image (Prod.mk γ)).subset fun ⟨γ, a⟩ n => Set.mem_biUnion (x := γ) (fun s => n ?_) ⟨a, n, rfl⟩)
      rintro ⟨g, x, y⟩
      obtain ⟨R', r⟩ := exists_region_smul P γ⁻¹ R
      filter_upwards [s, b a R'] with i s b z m
      grw [Cocycle.orbit, nnnorm_mul, b _ (r z m)]
      exact s g (.inl y) (.inr (l a (Set.mem_smul_set_iff_inv_smul_mem.1 x))) z m }

theorem Decays.in_series (d : Q.Decays j) : d.series.In j := fun γ =>
  ⟨(Equiv.mulLeft γ).prodCongr (.refl _), fun a => by simp [mul_smul, Cocycle.orbit, j.mul, mul_assoc]⟩

variable [OpensMeasurableSpace H] {L : Label K P Γ H} {s : L.Fun}

theorem In.op_mem (h : Q.In j) (e : j''.Same (j * j')) (m : s ∈ L.sections j') : Q.op L.toCuts s ∈ L.sections j'' :=
  Label.scalar_mem Q.isScalar h (fun γ => (e γ).mono fun _ => congrFun) m

theorem Decays.hasSum (d : Q.Decays j) (l : ∀ a, Q.Z a ⊆ L.window) (e : j''.Same (j * j')) (m : s ∈ L.sections j') :
    HasSum (fun γ : Γ => L.act j'' γ (Q.op L.toCuts s)) (d.series.op L.toCuts s) := by
  refine (d.series.hasSum _ s).prod_fiberwise fun γ => ?_
  convert (Q.hasSum _ s).map _ (Label.continuous_act (j := j'') γ) using 2 with a
  simp only [Function.comp]
  rw [only_mul _ (Q.isMult a), Label.act_mul ((e γ).mono fun _ => congrFun) (Q.isMult a), Label.act_only_of_mem m γ (Q.measurable a) (l a)]
  exact only_mul _ (d.series.isMult (γ, a)) s

end Terms

end SteinbergRankThree.Lam
