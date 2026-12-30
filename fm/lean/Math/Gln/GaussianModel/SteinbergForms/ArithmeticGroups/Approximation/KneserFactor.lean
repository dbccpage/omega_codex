import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.SpecialLinear

namespace SteinbergForms

open Filter Topology Subgroup
open scoped MatrixGroups Pointwise

structure DirectFactor (A B : Type*) [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B] where
  incl : B →* A
  proj : A →* B
  proj_incl (m) : proj (incl m) = m
  conj (g m) : g * incl m * g⁻¹ = incl (proj g * m * (proj g)⁻¹)
  continuous_incl : Continuous incl
  continuous_proj : Continuous proj

namespace DirectFactor

attribute [simp] proj_incl
attribute [fun_prop] continuous_incl continuous_proj

variable {A B : Type*} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B] {H : Subgroup A}

def rest (F : DirectFactor A B) (x : A) : A := (F.incl (F.proj x))⁻¹ * x

theorem rest_incl_mul (F : DirectFactor A B) (t x) : F.rest (F.incl t * x) = F.rest x := by simp [rest, mul_assoc]

theorem rest_mul_incl (F : DirectFactor A B) (t x) : F.rest (x * F.incl t) = F.rest x := by
  rw [eq_mul_of_mul_inv_eq (F.conj x t), rest_incl_mul]

def snd : DirectFactor (A × B) B := ⟨.inr .., .snd .., fun _ => rfl, fun _ _ => Prod.ext (by simp) rfl, .prodMk_right 1, continuous_snd⟩
def fst : DirectFactor (A × B) A := ⟨.inl .., .fst .., fun _ => rfl, fun _ _ => Prod.ext rfl (by simp), .prodMk_left 1, continuous_fst⟩

def eval {ι : Type*} [DecidableEq ι] (i : ι) : DirectFactor (ι → A) A :=
  ⟨.mulSingle (fun _ => A) i, Pi.evalMonoidHom _ i, by simp, fun _ _ => funext fun j => by obtain rfl | h := eq_or_ne j i <;> simp [*],
    continuous_mulSingle (A := fun _ => A) i, continuous_apply i⟩

def ofEquiv (e : A ≃ₜ* B) : DirectFactor A B := ⟨e.symm, e, by simp, by simp, e.symm.continuous, e.continuous⟩

def trans {C : Type*} [Group C] [TopologicalSpace C] (F : DirectFactor A B) (F' : DirectFactor B C) : DirectFactor A C :=
  ⟨F.incl.comp F'.incl, F'.proj.comp F.proj, by simp, fun _ _ => (F.conj ..).trans (congrArg _ (F'.conj ..)),
    F.continuous_incl.comp F'.continuous_incl, F'.continuous_proj.comp F.continuous_proj⟩

theorem normal [IsTopologicalGroup B] (F : DirectFactor A B) (c : IsClosed (H : Set A)) (d : Dense (F.proj '' H)) : (H.comap F.incl).Normal := by
  refine ⟨fun m h => d.induction (P := fun g => F.incl (g * m * g⁻¹) ∈ H) ?_ (c.preimage (by fun_prop))⟩
  rintro _ ⟨g, k, rfl⟩
  rw [← F.conj]; exact mul_mem (mul_mem k h) (inv_mem k)

variable [Base] [IsTopologicalGroup A] [T2Space A] [LocallyCompactSpace A] {K : Type*} [NontriviallyNormedField K]

theorem incl_mem (F : DirectFactor A SL(n, K)) (c : IsClosed (H : Set A)) (d : Dense (F.proj '' H)) {C : Set A} (k : IsCompact C)
    (co : ∀ g, ∃ h ∈ H, h * g ∈ C) (small : ∃ᶠ x in 𝓝 1, x ∈ H ∧ F.proj x ≠ 1) (m) : F.incl m ∈ H := by
  obtain ⟨V, v, cen, kV⟩ := local_compact_nhds (F.continuous_proj.tendsto' 1 1 (map_one _) SLn.eventually_center)
  obtain ⟨T, fin, esc⟩ := SLn.exists_escape K
  obtain ⟨W, st, o, one⟩ := eventually_nhds_iff.1 <| show ∀ᶠ z in 𝓝 1, ∀ t ∈ T, F.incl t * z * (F.incl t)⁻¹ ∈ V from
    fin.eventually_all.2 fun t _ => Continuous.tendsto' (f := (F.incl t * · * (F.incl t)⁻¹)) (by fun_prop) 1 1 (by simp) v
  let Z := (F.rest ·.2) '' (C ×ˢ (V \ W) ∩ (fun p : A × A => p.1 * p.2 * p.1⁻¹) ⁻¹' H)
  have r : Continuous F.rest := by unfold rest; fun_prop
  have z : IsCompact Z := ((k.prod (kV.diff o)).inter_right (c.preimage (by fun_prop))).image r.snd'
  have : 1 ∈ Z := by
    refine z.isClosed.mem_of_frequently_of_tendsto ((small.and_eventually v).mono ?_) (r.tendsto' 1 1 (by simp [rest]))
    rintro x ⟨⟨h, n⟩, m⟩
    by_contra out
    refine n <| cen m <| esc (F.proj '' {z ∈ V | F.rest z = F.rest x ∧ ∃ g, g * z * g⁻¹ = x}) _ (kV.image F.continuous_proj)
      (Set.image_mono fun _ h => h.1) ?_ ⟨x, ⟨m, rfl, 1, by simp⟩, rfl⟩
    rintro t ht _ ⟨z, ⟨m, e, g, q⟩, rfl⟩
    refine ⟨_, ⟨st z (by_contra fun w => ?_) t ht, by rw [← map_inv, rest_mul_incl, rest_incl_mul, e], g * (F.incl t)⁻¹, by rw [← q]; group⟩, by simp⟩
    obtain ⟨a, ha, b⟩ := co g
    refine out ⟨(a * g, z), ⟨⟨b, m, w⟩, show a * g * z * (a * g)⁻¹ ∈ H from ?_⟩, e⟩
    convert mul_mem (mul_mem ha h) (inv_mem ha) using 1
    rw [← q]; group
  obtain ⟨⟨g, z⟩, ⟨⟨-, v, w⟩, h : g * z * g⁻¹ ∈ H⟩, e⟩ := this
  replace e : F.incl (F.proj z) = z := inv_mul_eq_one.1 e
  have N := F.normal c d
  rw [← e, F.conj] at h
  refine (SLn.eq_top_of_normal (N := H.comap F.incl) (g := F.proj z) ?_ fun c => w ?_).ge (mem_top m)
  · simpa [mul_assoc] using N.conj_mem' _ h (F.proj g)
  · show z ∈ W
    rwa [← e, cen v c, map_one]

omit [Base] [IsTopologicalGroup A] [T2Space A] [LocallyCompactSpace A] in
theorem _root_.SteinbergForms.finite_image_of_eventually [IsTopologicalGroup A] {P : Type*} [Group P] (π : A →* P) {C : Set A} (k : IsCompact C) (s : C ⊆ H)
    (h : ∀ᶠ x in 𝓝 1, x ∈ H → π x = 1) : (π '' C).Finite := by
  refine k.induction_on (p := fun C => (π '' C).Finite) (by simp) (fun _ _ s f => f.subset (Set.image_mono s))
    (fun _ _ a b => by rw [Set.image_union]; exact a.union b) fun x m => ⟨π ⁻¹' {π x}, ?_, (Set.finite_singleton _).subset (Set.image_preimage_subset ..)⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((continuous_mul_const x⁻¹).tendsto' x 1 (by simp) h)] with y a b
  simpa [mul_inv_eq_one] using b (mul_mem (s a) (inv_mem (s m)))

theorem incl_mem_of_incl_mem {L Λ : Type*} [NontriviallyNormedField L] [Group Λ] (F : DirectFactor A SL(n, K)) (F' : DirectFactor A SL(n, L))
    (c : IsClosed (H : Set A)) (f : Λ →* A) (mem : ∀ γ, f γ ∈ H) (inj : Function.Injective (F.proj ∘ f)) (d : DenseRange (F.proj ∘ f))
    {C : Set A} (k : IsCompact C) (co : ∀ g, ∃ γ, f γ * g ∈ C) (h : ∀ m, F'.incl m ∈ H) (m) : F.incl m ∈ H := by
  choose γ co using co
  refine F.incl_mem c (d.mono (Set.range_subset_iff.2 fun γ => ⟨_, mem γ, rfl⟩)) k (fun g => ⟨_, mem _, co g⟩) (fun e => ?_) m
  simp only [not_and, not_not] at e
  have z (m) : F.proj (F'.incl m) = 1 := (SLn.eq_top_of_nhds (N := (F.proj.comp F'.incl).ker) <|
    ((F'.continuous_incl.tendsto' 1 1 (map_one _)).eventually e).mono fun m e => e (h m)).ge (mem_top m)
  have fin := (finite_image_of_eventually F.proj (k.inter_right c) Set.inter_subset_right e).preimage inj.injOn
  refine (((fin.image fun γ => (f γ)⁻¹).isCompact.mul k).image F'.continuous_proj).ne_univ (Set.eq_univ_of_forall fun m => ?_)
  exact ⟨F'.incl m, ⟨_, ⟨γ (F'.incl m), ⟨_, ⟨co _, mul_mem (mem _) (h m)⟩, by simp [z]⟩, rfl⟩, _, co _, inv_mul_cancel_left ..⟩, by simp⟩

end DirectFactor

end SteinbergForms
