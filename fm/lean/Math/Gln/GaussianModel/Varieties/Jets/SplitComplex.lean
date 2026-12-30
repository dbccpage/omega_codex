import Gln.GaussianModel.Varieties.Jets.TwoOutOfThree

noncomputable section
namespace GaussianVarieties.Jets
open Finset RamanujanBound Function DirectSum
open Fintype (card)

variable {A σ I Λ : Type} [Ring A] [Ring Λ] [BigLength Λ]

namespace Axial
variable [Fintype σ] [LinearOrder σ] {M : Type} [AddCommGroup M] [Module Λ M]

@[simps] def pi (P : Axial σ Λ M) (ι : Type) (a : ℤ) : Axial σ Λ (ι → M) where
  deg g := .pi .univ fun _ => P.deg (g + a)
  axis j := (P.axis j).compLeft ι
  axis_mem j g _ h i m := add_right_comm g a 1 ▸ P.axis_mem j (h i m)
  comm i j := LinearMap.ext fun v => funext fun l => LinearMap.congr_fun (P.comm i j) (v l)

omit [Fintype σ] [LinearOrder σ] in
theorem Finite.pi {P : Axial σ Λ M} (h : P.Finite) {ι : Type} [Fintype ι] {a} : (P.pi ι a).Finite := fun _ => mlen_pi_ne_top_of_forall fun _ => h _

theorem defect_pi {P : Axial σ Λ M} (h : P.Finite) {ι : Type} [Fintype ι] {a g} : (P.pi ι a).defect g ≤ card ι * P.defect (g + a) := by
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by simp) (defect_nonneg h)), ENNReal.ofReal_mul (by simp), ofReal_defect h, ofReal_defect h.pi,
    homOf_one, homOf_one, ENNReal.ofReal_natCast]
  let t : (Finset σ → ι → M) →ₗ[Λ] ι → Finset σ → M := ⟨⟨swap, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have e (c T i) : kos (P.pi ι a).axis c T i = kos P.axis (c · i) T := by simp [kos_apply]
  refine le_trans (le_trans (gap_le le_rfl ?_) ((gap_comap t _).trans_le (gap_le ?_ le_rfl)))
    ((gap_pi (A := fun _ : ι => P.chains (g + a) ⊓ (kos P.axis).ker) (B := fun _ => (P.chains (g + a)).map (kos P.axis))).trans (by simp [hom]))
  · intro c m
    choose b hb q using fun i => m i trivial
    exact ⟨swap b, fun T t i _ => add_right_comm g a _ ▸ hb i T t, funext₂ fun T i => (e ..).trans (congrFun (q i) T)⟩
  · rintro _ ⟨c, ⟨m, z⟩, rfl⟩ i t
    exact ⟨fun T u => (congrArg P.deg (add_right_comm g _ a)).le (m T u i t), funext fun T => (e ..).symm.trans (congrFun₂ z T i)⟩

variable (σ Λ) in
structure Step (c : ℕ) where
  (M N : ModuleCat.{0} Λ)
  P : Axial σ Λ M
  Q : Axial σ Λ N
  fin : P.Finite
  d : M →ₗ[Λ] N
  h : σ → N →ₗ[Λ] M
  hd : P.Hom Q 0 d
  hh (j) : Q.Hom P c (h j)
  eq (j m) : d (h j (d m)) = d ((P.axis j ^ c) m)

def Step.rel {c} (s : Step σ Λ c) : (σ → s.M) →ₗ[Λ] s.M := ∑ j, (s.P.axis j ^ c - s.h j ∘ₗ s.d) ∘ₗ .proj j

theorem Step.rel_single {c} (s : Step σ Λ c) (j m) : s.rel (Pi.single j m) = (s.P.axis j ^ c) m - s.h j (s.d m) := by
  rw [rel, LinearMap.sum_apply, Fintype.sum_eq_single j] <;> simp +contextual

omit [LinearOrder σ] in
theorem Step.d_rel {c} (s : Step σ Λ c) (m) : s.d (s.rel m) = 0 := by simp [rel, s.eq]

def Step.next {c} (s : Step σ Λ c) : Step σ Λ c where
  M := .of Λ (σ → s.M)
  N := s.M
  P := s.P.pi σ (-c)
  Q := s.P
  fin := s.fin.pi
  d := s.rel
  h j := .single Λ (fun _ => s.M) j
  hd := ⟨fun {g v} h => by
    rw [rel, LinearMap.sum_apply]
    exact sum_mem fun j _ => sub_mem (s.P.pow_mem j c (h j trivial) (by ring)) (by simpa using (s.hh j).mem (s.hd.mem (h j trivial))), fun j m => by
    have e (i m) : (s.P.axis i ^ c) (s.P.axis j m) = s.P.axis j ((s.P.axis i ^ c) m) := LinearMap.congr_fun ((s.P.comm i j).pow_left c) m
    simp [rel, e, s.hd.comm, (s.hh _).comm]⟩
  hh j := ⟨fun h i _ => by by_cases e : i = j <;> simp [e, h], fun _ _ => funext fun i => by by_cases e : i = j <;> simp [e]⟩
  eq j m := by
    have e (i m) : (s.P.axis i ^ c) ((s.P.axis j ^ c) m) = (s.P.axis j ^ c) ((s.P.axis i ^ c) m) := LinearMap.congr_fun ((s.P.comm i j).pow_pow c c) m
    have p (n : ℕ) : ((s.P.axis j).compLeft σ ^ n) m = fun i => (s.P.axis j ^ n) (m i) := by induction n <;> simp [pow_succ', *]; rfl
    refine (s.rel_single ..).trans ?_
    rw [s.d_rel]
    simp [rel, p, e, s.hd.pow, (s.hh _).pow]

theorem exact_le {L N : Type} [AddCommGroup L] [Module Λ L] [AddCommGroup N] [Module Λ N] {P₂ : Axial σ Λ L} {P₁ : Axial σ Λ M} {P₀ : Axial σ Λ N}
    (f₂ : P₂.Finite) (f₁ : P₁.Finite) (f₀ : P₀.Finite) {f g} (hf : P₂.Hom P₁ 0 f) (hg : P₁.Hom P₀ 0 g) (z : ∀ m, g (f m) = 0) {c : ℕ} {ε : ℝ}
    (split : ∀ j, ∃ h h', P₀.Hom P₁ c h ∧ P₁.Hom P₂ c h' ∧ ∀ m, h (g m) + f (h' m) = (P₁.axis j ^ c) m)
    (small : ∀ q : ℤ, |q| ≤ card σ * c → P₂.defect q ≤ ε ∧ P₁.defect q ≤ ε) :
    rlen Λ (P₁.deg 0) ≤ rlen Λ ((P₁.deg 0).map g) + rlen Λ ((P₂.deg 0).map f) + loss σ c * ε := by
  choose h h' hh hh' split using split
  let s (p : ℕ) : Step σ Λ c := p.rec ⟨.of Λ L, .of Λ M, P₂, P₁, f₂, f, h', hf, hh', fun j m => by simpa [z, hf.pow] using split j (f m)⟩ fun _ => .next
  let T (p : ℕ) : Σ V : ModuleCat.{0} Λ, Axial σ Λ V := p.casesOn ⟨.of Λ N, P₀⟩ fun p => ⟨(s p).N, (s p).Q⟩
  have pos : 0 ≤ ε := (defect_nonneg f₂).trans (small 0 (by simp; positivity)).1
  have le (p : ℕ) (q) : (s p).P.defect q ≤ (card σ + 1) ^ p * P₂.defect (q - p * c) := by
    induction p generalizing q with
    | zero => simp [s]
    | succ p ih =>
      refine (defect_pi (s p).fin).trans ?_
      rw [pow_succ', mul_assoc]
      exact mul_le_mul (by simp) ((ih _).trans_eq (by congr 2; push_cast; ring)) (defect_nonneg (s p).fin) (by positivity)
  refine homology_le' (M := fun p => (T p).1) (fun p => (T p).2) (fun | 0 => f₀ | 1 => f₁ | p + 2 => (s p).fin) (fun | 0 => g | p + 1 => (s p).d)
    (fun | 0 => hg | p + 1 => (s p).hd) (fun | 0 => z | p + 1 => (s p).d_rel)
    (fun j => ⟨fun | 0 => h j | p + 1 => (s p).h j, fun | 0 => hh j | p + 1 => (s p).hh j,
      fun | 0, _ => split j | p + 1, _ => fun m => add_eq_of_eq_sub' ((s p).rel_single j m)⟩) fun p l q k => ?_
  obtain _ | p := p
  · exact (small _ (by simp; exact_mod_cast k)).2.trans (le_mul_of_one_le_left pos (one_le_pow₀ (by simp)))
  · refine (le p _).trans (mul_le_mul (pow_le_pow_right₀ (by simp) (by omega)) (small _ ?_).1 (defect_nonneg f₂) (by positivity))
    zify at k l
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

end Axial

namespace AdditiveFunctorModule
variable {s : I → Scale A σ} {P : Set (I → Idx)} (M : AdditiveFunctorModule s P Λ) {U V W : P} {a b c : ℤ}

abbrev Total (V : P) := ⨁ a, M.obj V a

def incl (V : P) (a : ℤ) : M.obj V a →ₗ[Λ] M.Total V := lof Λ ℤ (M.obj V ·) a

theorem incl_injective : Injective (M.incl V a) := DirectSum.of_injective (β := (M.obj V ·)) a

def total (V W : P) (e : ℤ) (f : ∀ i, Matrix (V.1 i) (W.1 i) A) : M.Total V →ₗ[Λ] M.Total W :=
  toModule Λ ℤ _ fun a => M.incl W (a + e) ∘ₗ M.map V W a _ f

theorem total_incl {e} (h : a + e = b) (f m) : M.total V W e f (M.incl V a m) = M.incl W b (M.map V W a b f m) := by
  subst h; exact toModule_lof ..

@[elab_as_elim] theorem total_induction {C : M.Total V → Prop} (incl : ∀ a m, C (M.incl V a m)) (add : ∀ m n, C m → C n → C (m + n)) (m) : C m :=
  DirectSum.induction_on m (by simpa using incl 0 0) incl add

theorem total_mul {f : ∀ i, Matrix (U.1 i) (V.1 i) A} {g : ∀ i, Matrix (V.1 i) (W.1 i) A} (hf : ∀ i, (s i).Maps 0 a (f i)) (hg : ∀ i, (s i).Maps 0 b (g i)) (e : a + b = c) (m) :
    M.total V W b g (M.total U V a f m) = M.total U W c (fun i => f i * g i) m := by
  refine M.total_induction (fun d m => ?_) (by simp +contextual) m
  rw [M.total_incl rfl, M.total_incl rfl, M.total_incl (b := d + a + b) (by omega), ← M.map_mul (b := d + a) (fun i => (hf i).cast) fun i => (hg i).cast]; rfl

theorem total_add {f g} (hf : ∀ i, (s i).Maps 0 a (f i)) (hg : ∀ i, (s i).Maps 0 a (g i)) (m) :
    M.total V W a f m + M.total V W a g m = M.total V W a (fun i => f i + g i) m := by
  refine M.total_induction (fun d m => ?_) (fun _ _ a b => by simp only [_root_.map_add, ← a, ← b]; abel) m
  simp only [M.total_incl rfl]
  rw [M.map_add (fun i => (hf i).cast) fun i => (hg i).cast]; simp

theorem map_zero : M.map V W a b (fun _ => 0) = 0 := by
  simpa using M.map_add (V := V) (W := W) (a := a) (b := b) (fun _ => Scale.maps_zero) fun _ => Scale.maps_zero

theorem total_zero (m) : M.total V W a (fun _ => 0) m = 0 := M.total_induction (by simp [M.total_incl rfl, M.map_zero]) (by simp +contextual) m

theorem total_comm {f : ∀ i, Matrix (V.1 i) (W.1 i) A} (hf : ∀ i, (s i).Maps 0 a (f i)) (j m) :
    M.total V W a f (M.total V V 1 (fun i => (s i).pow _ j 1) m) = M.total W W 1 (fun i => (s i).pow _ j 1) (M.total V W a f m) := by
  rw [M.total_mul (a := 1) (fun i => (s i).maps_pow j (c := 1) rfl) hf (add_comm ..), M.total_mul (b := 1) hf (fun i => (s i).maps_pow j (c := 1) rfl) rfl]
  simp only [Scale.pow_comm]

def axial (V : P) (a : ℤ) : Axial σ Λ (M.Total V) where
  deg g := (M.incl V (a + g)).range
  axis j := M.total V V 1 fun i => (s i).pow _ j 1
  axis_mem _ _ _ := fun ⟨_, e⟩ => ⟨_, e ▸ (M.total_incl (add_assoc ..) ..).symm⟩
  comm i j := LinearMap.ext fun m => M.total_comm (a := 1) (f := fun l => (s l).pow _ i 1) (fun l => (s l).maps_pow i rfl) j m

theorem axial_deg {g} (e : a + g = b) : (M.axial V a).deg g = (M.incl V b).range := e ▸ rfl

theorem axial_pow (j) (n : ℕ) (m) : ((M.axial V a).axis j ^ n) m = M.total V V n (fun i => (s i).pow _ j n) m := by
  induction n with
  | zero =>
    refine M.total_induction (fun d m => ?_) (fun _ _ a b => by simp only [_root_.map_add, a, b]) m
    simp [M.total_incl (add_zero d), Scale.pow, M.map_one]
  | succ n h =>
    rw [pow_succ', Module.End.mul_apply, h]
    simp only [Scale.pow_add]
    exact M.total_mul (fun i => (s i).maps_pow j (zero_add _)) (fun i => (s i).maps_pow j (c := 1) (b := 1) rfl) rfl m

theorem axial_hom {f : ∀ i, Matrix (V.1 i) (W.1 i) A} (hf : ∀ i, (s i).Maps a (b + c) (f i)) : (M.axial V a).Hom (M.axial W b) c (M.total V W (b + c - a) f) :=
  ⟨fun ⟨_, e⟩ => ⟨_, e ▸ (M.total_incl (by omega) ..).symm⟩, M.total_comm fun i => (hf i).cast⟩

theorem mlen_range_incl : moduleLength Λ (M.incl V a).range = moduleLength Λ (M.obj V a) := (moduleLength_congr (.ofInjective _ M.incl_injective)).symm

theorem axial_finite : (M.axial V a).Finite := fun _ => M.mlen_range_incl.trans_ne (M.finite _ _)

theorem relLength_axial {g} (e : a + g = b) : rlen Λ ((M.axial V a).deg g) = M.dim V b := e ▸ congrArg _ M.mlen_range_incl

theorem relLength_total {g d} (e : a + g = b) (e' : b + d = c) (f) : rlen Λ (((M.axial V a).deg g).map (M.total V W d f)) = M.rank V W b c f := by
  rw [M.axial_deg e, ← LinearMap.range_comp, show M.total V W d f ∘ₗ M.incl V b = M.incl W c ∘ₗ _ from LinearMap.ext (M.total_incl e' f),
    LinearMap.range_comp]
  exact congrArg _ (moduleLength_map₂ _ M.incl_injective)

theorem total_split {a₂ a₁ a₀ : ℤ} {n : ℕ} {f : ∀ i, Matrix (U.1 i) (V.1 i) A} {g : ∀ i, Matrix (V.1 i) (W.1 i) A}
    {h : ∀ i, Matrix (W.1 i) (V.1 i) A} {h' : ∀ i, Matrix (V.1 i) (U.1 i) A} (j) (hf : ∀ i, (s i).Maps a₂ a₁ (f i)) (hg : ∀ i, (s i).Maps a₁ a₀ (g i))
    (hh : ∀ i, (s i).Maps a₀ (a₁ + n) (h i)) (hh' : ∀ i, (s i).Maps a₁ (a₂ + n) (h' i)) (e : ∀ i, g i * h i + h' i * f i = (s i).pow _ j n) (m) :
    M.total W V (a₁ + n - a₀) h (M.total V W (a₀ + 0 - a₁) g m) + M.total U V (a₁ + 0 - a₂) f (M.total V U (a₂ + n - a₁) h' m) =
      ((M.axial V a₁).axis j ^ n) m := by
  rw [M.total_mul (c := n) (fun i => (hg i).cast) (fun i => (hh i).cast) (by ring), M.total_mul (c := n) (fun i => (hh' i).cast) (fun i => (hf i).cast) (by ring),
    M.total_add (fun i => ((hg i).mul (hh i)).cast) fun i => ((hh' i).mul (c := a₁ + n) (hf i).cast).cast, axial_pow]
  simp only [e]

variable [Fintype σ] [LinearOrder σ]

theorem defect_axial {g} : (M.axial V a).defect g = M.defect V (a + g) := by
  let ι := LinearMap.piMap fun T : Finset σ => M.incl V (a + g + #T)
  have i : Injective ι := .piMap fun _ => M.incl_injective
  have e : (M.axial V a).chains g = ι.range := SetLike.coe_injective <| by
    simp only [Axial.chains, M.axial_deg (add_assoc ..).symm]
    exact (Set.range_piMap _).symm
  have k : kos (M.axial V a).axis ∘ₗ ι = ι ∘ₗ M.koszul V (a + g) := LinearMap.ext fun m => funext fun T => by
    simp only [LinearMap.comp_apply, kos_apply, ι, LinearMap.coe_piMap, Pi.map_apply, koszul, LinearMap.pi_apply, LinearMap.sum_apply, map_sum,
      LinearMap.smul_apply, map_zsmul]
    exact sum_congr rfl fun j h => congrArg _ (M.total_incl (by have := card_erase_add_one h; omega) ..)
  rw [Axial.defect, e, ← LinearMap.range_comp, k, LinearMap.range_comp, rlen, rlen, moduleLength_map₂ _ i, ← moduleLength_congr (.ofInjective _ i)]; rfl

variable {tw : ℕ → ℤ} {L : ∀ i, Cx (s i) tw} (hP : ∀ p, (fun i => (L i).V p) ∈ P) {c p : ℕ} {g : ℤ} {ε : ℝ}

theorem defect_nonneg (V a) : 0 ≤ M.defect V a := by simpa [defect_axial] using Axial.defect_nonneg (g := 0) (M.axial_finite (V := V) (a := a))

omit [Fintype σ] [LinearOrder σ] in
theorem homology_nonneg : 0 ≤ M.homology L hP p g := by
  have := (gap_eq (A := ⊤) (M.map ⟨_, hP (p + 1)⟩ ⟨_, hP p⟩ (tw (p + 1) + g) (tw p + g) fun i => (L i).d p)
    (B := (M.map ⟨_, hP (p + 1 + 1)⟩ ⟨_, hP (p + 1)⟩ (tw (p + 1 + 1) + g) _ fun i => (L i).d (p + 1)).range) (by simpa using M.finite _ _) ?_).2
  · rw [Submodule.map_top, rlen, moduleLength_top] at this
    exact ENNReal.toReal_nonneg.trans_eq this
  rw [top_inf_eq, LinearMap.range_le_ker_iff, M.map_mul (fun i => ((L i).maps _).cast) fun i => ((L i).maps _).cast]
  simp only [Cx.d_d, M.map_zero]

theorem homology_zero_le (split : ∀ i, (L i).Split c (card σ + 1)) (small : M.Small L hP (card σ + 1) (card σ * c) g ε) :
    M.homology L hP 0 g ≤ loss σ c * ε := by
  choose h hh e using split
  let V (q) : P := ⟨_, hP q⟩
  have := Axial.homology_le (g := g) (c := c) (ε := ε) (M := fun q => M.Total (V q)) (fun q => M.axial (V q) (tw q)) (fun _ => M.axial_finite)
    (fun q => M.total (V (q + 1)) (V q) (tw q + 0 - tw (q + 1)) fun i => (L i).d q) (fun q => M.axial_hom fun i => ((L i).maps q).cast) (fun q m => ?_)
    (fun j => ⟨fun q => M.total (V q) (V (q + 1)) (tw (q + 1) + c - tw q) fun i => h i j q, fun q => M.axial_hom fun i => hh i j q, fun q l => ?_⟩)
    fun q l n k => by simpa only [defect_axial, add_assoc] using small (q + 1) (by omega) n k
  · rw [M.relLength_axial rfl, M.relLength_total rfl (c := tw 0 + g) (by ring_nf), M.relLength_total rfl (c := tw 1 + g) (by ring_nf)] at this
    rw [homology, sub_sub, sub_le_iff_le_add']
    exact this
  · refine (M.total_mul (U := V (q + 1 + 1)) (V := V (q + 1)) (W := V q) (fun i => ((L i).maps (q + 1)).cast) (fun i => ((L i).maps q).cast) rfl m).trans ?_
    rw [show (fun i => (L i).d (q + 1) * (L i).d q) = fun _ => 0 from funext fun i => (L i).d_d q]
    exact M.total_zero m
  · exact M.total_split (U := V (q + 1 + 1)) (V := V (q + 1)) (W := V q) j (fun i => (L i).maps (q + 1)) (fun i => (L i).maps q)
      (fun i => hh i j q) (fun i => hh i j (q + 1)) fun i => e i j q (by omega)

theorem homology_le (split : ∀ i, (L i).Split c (p + card σ + 1)) (small : M.Small L hP (p + card σ + 1) (card σ * c) g ε) :
    M.homology L hP p g ≤ loss σ c * ε :=
  M.homology_zero_le (L := fun i => (L i).drop p) (fun q => hP (p + q)) (fun i => (split i).drop (n := card σ + 1)) fun q _ => small (p + q) (by omega)

theorem exact_le {U V W : P} {a₂ a₁ a₀ : ℤ} {f g} (split : ∀ i, (s i).Splits c a₂ a₁ a₀ (f i) (g i)) (le : a₂ ≤ a₁)
    (small : ∀ a ∈ Icc (a₂ - card σ * c) (a₁ + card σ * c), M.defect U a ≤ ε ∧ M.defect V a ≤ ε) :
    M.dim V a₁ ≤ M.rank U V a₂ a₁ f + M.rank V W a₁ a₀ g + loss σ c * ε := by
  choose h h' hh hh' e using fun i => (split i).out
  have := Axial.exact_le (c := c) (ε := ε) M.axial_finite M.axial_finite M.axial_finite
    (M.axial_hom (V := U) (W := V) (a := a₂) (b := a₁) fun i => (split i).left.cast) (M.axial_hom (W := W) (b := a₀) fun i => (split i).right.cast) (fun m => ?_)
    (fun j => ⟨_, _, M.axial_hom (hh · j), M.axial_hom (hh' · j), M.total_split j (split · |>.left) (split · |>.right) (hh · j) (hh' · j) (e · j)⟩) fun q l => ?_
  · rw [M.relLength_axial (add_zero _), M.relLength_total (add_zero _) (c := a₀) (by ring), M.relLength_total (add_zero _) (c := a₁) (by ring)] at this
    linarith
  · rw [M.total_mul (fun i => (split i).left.cast) (fun i => (split i).right.cast) rfl]
    simp only [(split _).zero, total_zero]
  · rw [abs_le] at l
    simp only [defect_axial]
    exact ⟨(small _ (mem_Icc.2 (by omega))).1, (small _ (mem_Icc.2 (by omega))).2⟩

end AdditiveFunctorModule
end GaussianVarieties.Jets
