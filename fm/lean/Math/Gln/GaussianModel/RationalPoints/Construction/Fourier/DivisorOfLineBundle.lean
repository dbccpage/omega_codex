import Gln.GaussianModel.RationalPoints.Construction.Fourier.PicardGroup
import Gln.GaussianModel.RationalPoints.Construction.Family.LinearSystem.Defs

noncomputable section
namespace GaussianFoundations.Points.Construction.LineBundle
open Filter Module
variable {k : Type} [Field k] [Ground k] {ι : Type} [Finite ι] {ξ η : LineBundle (M k)} {D E : M k →₀ ℤ} {f g : M k → k}

theorem cofinite_le_zariski (p : M k) : cofinite ≤ zariski p := fun _ ⟨_, _, h, n, e⟩ => (h.eventually_ne_zero n).mono e

theorem eq_of_cofinite (h : f ∈ ξ.sec) (h' : g ∈ ξ.sec) (e : ∀ᶠ p in cofinite, f p = g p) (p) : f p = g p := by
  by_contra n
  obtain ⟨q, a, b⟩ := (e.and (cofinite_le_zariski p ((sub_mem h h' p).near (sub_ne_zero.2 n)))).exists
  exact b (sub_eq_zero.2 a)

theorem free_of_isSystem {U : Submodule k (M k → k)} {a} (h : IsSystem U a) (l : 2 ≤ a) (p) : ∃ f ∈ U, f p ≠ 0 :=
  let ⟨f, m, e⟩ := h.interpolates (S := {p}) (by simp; omega) 1; ⟨f, m, by simp [e p]⟩

private theorem exists_large (l : 2 ≤ D.degree) : ∃ ξ : LineBundle (M k), Sec D ≤ ξ.sec := by
  obtain ⟨n, u, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (Module.Finite.iff_fg.1 (inferInstance : FiniteDimensional k (Sec D)))
  have free := free_of_isSystem (isSystem_sec D) l
  have f : IsFrame fun p i => u i p := .of_stalk
    (fun p z => let ⟨f, m, n⟩ := free p; n ((e.ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 (congrFun z))) : _ ≤ LinearMap.ker (.proj p)) m))
    fun p => let ⟨f, m, n⟩ := free p; ⟨f⁻¹, by simpa, fun i =>
      stalk_congr ((isSystem_sec D).regularAt (e.le (Submodule.subset_span ⟨i, rfl⟩)) m n) (.of_forall fun _ => div_eq_inv_mul ..)⟩
  exact ⟨_, e.ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 f.mem))⟩

theorem exists_ofDiv' : ∃ O : (M k →₀ ℤ) → LineBundle (M k), (∀ D E, O (D + E) = O D * O E) ∧ ∀ D, (O D).sec = Sec D := by
  choose! O h using fun D : M k →₀ ℤ => exists_large (D := D)
  have free {D : M k →₀ ℤ} := free_of_isSystem (isSystem_sec D)
  have add {D E : M k →₀ ℤ} (d : 2 ≤ D.degree) (e : 2 ≤ E.degree) : O D * O E = O (D + E) := ext_at fun p =>
    let ⟨f, a, n⟩ := free d p; let ⟨g, b, m⟩ := free e p
    ⟨f * g, mul_ne_zero n m, mul_mem (h D d a) (h E e b) p, h _ (by rw [map_add]; omega) (mul_mem_sec a b) p⟩
  have (D : M k →₀ ℤ) : ∃ E : M k →₀ ℤ, 2 ≤ E.degree ∧ 2 ≤ (D + E).degree :=
    ⟨.single 0 (max 2 (2 - D.degree)), by simp only [map_add, Finsupp.degree_single]; omega⟩
  choose P a b using this
  refine ⟨fun D => O (D + P D) / O (P D), fun D E => ?_, fun D => Submodule.ext fun f => ?_⟩
  · have s {D E : M k →₀ ℤ} (d : 2 ≤ D.degree) (e : 2 ≤ E.degree) : 2 ≤ (D + E).degree := by rw [map_add]; omega
    dsimp only
    rw [div_mul_div_comm, add (b D) (b E), add (a D) (a E), div_eq_div_iff_mul_eq_mul, add (b _) (s (a D) (a E)), add (s (b D) (b E)) (a _)]
    congr 1; abel
  rw [mem_sec]
  refine forall_congr' fun p => ?_
  obtain ⟨g, m, n⟩ := free (a D) p
  obtain ⟨g', m', n'⟩ := free (b D) p
  have c := (h _ (b D) m' p).div (h _ (a D) m p) n
  have c' := (mem_sec.1 m' p).div (mem_sec.1 m p) n
  have z := div_ne_zero n' n
  have e : ∀ᶠ q in zariski p, f q / (g' q / g q) * (g' q / g q) = f q := (c.near z).mono fun _ => div_mul_cancel₀ _
  refine ⟨fun s => ?_, fun s => (c.smul (Roch.Lim.regularAt (Roch.pole_zero.1 (by simpa using s.div c' z)))).congr e⟩
  simpa [z, zariski_self e] using ((Roch.pole_zero.2 (Roch.lim (s.div_mem c z))).mul c').congr ((e.filter_mono (cofinite_le_zariski p)).mono fun _ => .symm)

theorem exists_cls_of {O : (M k →₀ ℤ) → LineBundle (M k)} (o : ∀ D, (O D).sec = Sec D) {u : M k → ι → k} (h : IsFrame u) : ∃ D, (of u).cls = (O D).cls := by
  obtain ⟨j, n⟩ := h.exists_ne 0
  have z := ((h.mem j 0).near n).filter_mono (cofinite_le_zariski 0)
  obtain ⟨D, f, m, free, e⟩ := exists_free_system (fun i => ⟨0, h.div_mem n i⟩) (z.frequently.mono fun _ z => ⟨j, div_ne_zero z z⟩)
  rw [← o] at m
  have c (a b : ι) := eq_of_cofinite (mul_mem (h.mem a) (m b)) (mul_mem (h.mem b) (m a)) (e.mono fun p e => by rw [← e, ← e]; ring)
  refine ⟨D, cls_eq_of_span (v := fun p i => f i p) h.mem m fun p => ⟨h.ne p, ?_⟩⟩
  obtain ⟨a, n⟩ := free p
  have e : u p = (u p a / f a p) • (f · p) := funext fun b => by have := c a b p; simp; grind
  rw [e, Submodule.span_singleton_smul_eq (left_ne_zero_of_smul (e ▸ h.ne p)).isUnit]

end GaussianFoundations.Points.Construction.LineBundle
