import Gln.GaussianModel.Varieties.Jets.FreeComplex
import Gln.GaussianModel.Cohomology.Classes.ModuleProduct
import Gln.GaussianModel.Ramanujan.Variety.Constructions

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Fibre
open RamanujanBound RamanujanBound.Variety Function Finset CategoryTheory
open Jets (rlen kos)

section
variable {Λ M N : Type} [Ring Λ] [BigLength Λ] [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N] {A B : Submodule Λ M} (f : M →ₗ[Λ] N)

variable (Λ M) in
class FinLen : Prop where
  out : moduleLength Λ M ≠ ⊤

theorem FinLen.of_le [h : FinLen Λ N] (l : moduleLength Λ M ≤ moduleLength Λ N) : FinLen Λ M := ⟨ne_top_of_le_ne_top h.1 l⟩
instance [FinLen Λ A] : FinLen Λ (A.map f) := .of_le (moduleLength_map_le f A)
instance [FinLen Λ A] : FinLen Λ ↥(A ⊓ B) := .of_le (moduleLength_mono inf_le_left)

theorem realLength_nonneg : 0 ≤ rlen Λ M := ENNReal.toReal_nonneg
theorem realLength_le [h : FinLen Λ N] (l : moduleLength Λ M ≤ moduleLength Λ N) : rlen Λ M ≤ rlen Λ N := ENNReal.toReal_mono h.1 l
theorem realLength_mono [FinLen Λ B] (l : A ≤ B) : rlen Λ A ≤ rlen Λ B := realLength_le (moduleLength_mono l)
theorem relLength_eq (e : A = B) : rlen Λ A = rlen Λ B := e ▸ rfl
theorem realLength_bot (h : ∀ m ∈ A, m = 0) : rlen Λ A = 0 := by rw [(Submodule.eq_bot_iff A).2 h]; simp [rlen]

variable (A) in
theorem rlen_eq_rlen_inf_ker_add_rlen_map [FinLen Λ A] : rlen Λ A = rlen Λ ↥(A ⊓ f.ker) + rlen Λ (A.map f) := by
  rw [rlen, moduleLength_eq_ker_add_range (f ∘ₗ A.subtype), LinearMap.range_comp, Submodule.range_subtype, moduleLength_congr (A.equivSubtypeMap _), LinearMap.ker_comp,
    Submodule.map_comap_subtype]
  exact ENNReal.toReal_add FinLen.out FinLen.out

theorem realLength_map (i : Injective f) : rlen Λ (A.map f) = rlen Λ A := congrArg ENNReal.toReal (moduleLength_congr (A.equivMapOfInjective f i).symm)

theorem rlen_map_sub_rlen_map_le [FinLen Λ B] (l : A ≤ B) : rlen Λ (B.map f) - rlen Λ (A.map f) ≤ rlen Λ B - rlen Λ A := by
  have := FinLen.of_le (moduleLength_mono l)
  linarith [rlen_eq_rlen_inf_ker_add_rlen_map A f, rlen_eq_rlen_inf_ker_add_rlen_map B f, realLength_mono (inf_le_inf_right f.ker l)]

theorem moduleLength_pi₂ {ι : Type} [Fintype ι] (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module Λ (M i)] : moduleLength Λ (∀ i, M i) = ∑ i, moduleLength Λ (M i) :=
  (objectLength_congr (ModuleCat.biproductIsoPi fun i => .of Λ (M i)).symm).trans (objectLength_biproduct _)

theorem mlen_pi_eq_sum₂ {ι : Type} [Fintype ι] (A : ι → Submodule Λ M) : moduleLength Λ (Submodule.pi .univ A) = ∑ i, moduleLength Λ (A i) :=
  .trans (moduleLength_congr ⟨⟨⟨fun c i => ⟨c.1 i, c.2 i trivial⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun c => ⟨(c ·), fun i _ => (c i).2⟩, fun _ => rfl, fun _ => rfl⟩) (moduleLength_pi₂ (A ·))

instance {ι : Type} [Fintype ι] (A : ι → Submodule Λ M) [∀ i, FinLen Λ (A i)] : FinLen Λ (Submodule.pi .univ A) :=
  ⟨mlen_pi_eq_sum₂ A ▸ ENNReal.sum_ne_top.2 fun _ _ => FinLen.out⟩

theorem realLength_pi {ι : Type} [Fintype ι] (A : ι → Submodule Λ M) [∀ i, FinLen Λ (A i)] : rlen Λ (Submodule.pi .univ A) = ∑ i, rlen Λ (A i) :=
  (congrArg _ (mlen_pi_eq_sum₂ A)).trans (ENNReal.toReal_sum fun _ _ => FinLen.out)

end

variable {k Λ σ : Type} [Field k] [Ring Λ] [Algebra k Λ] {X : Variety k} (x : X.System σ) (E F G : X.Rep Λ) (j : σ) (b c : ℤ)

def piece : Submodule Λ E := ⟨(E.deg (b • x.deg)).toAddSubmonoid, fun r _ => E.act_mem r⟩

def mulBy : Module.End Λ E := ⟨⟨(x.val j • ·), smul_add _⟩, fun r m => (smul_comm r _ m).symm⟩

variable {x E b c} in
theorem smul_mem_piece {m : E} (h : m ∈ piece x E b) (e : b + 1 = c := by first | rfl | omega) : x.val j • m ∈ piece x E c :=
  E.smul_mem' (x.mem j) h (by rw [← e]; module)

def axial : Jets.Axial σ Λ E := ⟨piece x E, mulBy x E, fun j _ _ h => smul_mem_piece j h, fun i j => LinearMap.ext (smul_comm (x.val i) (x.val j))⟩

abbrev tw : X.Rep Λ := E.twist (c • x.deg)

theorem piece_tw : piece x (tw x E c) b = piece x E (b + c) := by ext; simp [piece, add_smul]

theorem tw_tw : tw x (tw x E c) b = tw x E (b + c) := by
  have (d d' : X.G → Submodule k E) (e : d = d') (p q p' q' r r') :
      (⟨{ carrier := E, deg := d, internal := p, smul_mem := @q }, E.act, r⟩ : X.Rep Λ) = ⟨{ carrier := E, deg := d', internal := p', smul_mem := @q' }, E.act, r'⟩ := by
    subst e; rfl
  exact this (fun g => E.deg (g + b • x.deg + c • x.deg)) _ (by simp only [add_smul, add_assoc]) ..

def Short : Prop := ∃ (u : E ⟶ F) (v : F ⟶ G), Injective u.hom ∧ Exact u.hom v.hom ∧ Surjective v.hom

def mulTo : tw x E (-1) ⟶ E := ⟨⟨LinearMap.lsmul X.A E (x.val j), fun h => E.smul_mem' (x.mem j) h⟩, fun r m => ((E.act r).map_smul _ m).symm⟩

variable {E F G}

theorem short_ker (u : E ⟶ F) : Short (Rep.ker u) E (Rep.image u) :=
  ⟨Rep.fromKer u, Rep.toImage u, Subtype.val_injective, fun m => Subtype.ext_iff.trans (LinearMap.exact_subtype_ker_map u.hom m), u.hom.surjective_rangeRestrict⟩

theorem short_coker (u : E ⟶ F) : Short (Rep.image u) F (Rep.coker u) :=
  ⟨Rep.fromImage u, Rep.toCoker u, Subtype.val_injective, LinearMap.exact_subtype_mkQ _, Submodule.mkQ_surjective _⟩

theorem short_of_injective (u : E ⟶ F) (i : Injective u.hom) : Short E F (Rep.coker u) :=
  ⟨u, Rep.toCoker u, i, LinearMap.exact_map_mkQ_range _, Submodule.mkQ_surjective _⟩

theorem Short.twist : Short E F G → Short (tw x E c) (tw x F c) (tw x G c) := fun ⟨u, v, h⟩ => ⟨Rep.twistMap u _, Rep.twistMap v _, h⟩

variable {x b} in
theorem exists_lift (u : E ⟶ F) {n : F} (h : n ∈ piece x F b) (r : n ∈ Set.range u.hom) : ∃ m ∈ piece x E b, u m = n :=
  have ⟨m, e⟩ := (Rep.mem_range_part (u := u) (n := ⟨n, h⟩)).2 r
  ⟨m.1, m.2, congr(($e).1)⟩

theorem map_piece (u : E ⟶ F) : (piece x E b).map u.lin = piece x F b ⊓ u.lin.range :=
  le_antisymm (Submodule.map_le_iff_le_comap.2 fun m h => ⟨u.mod.map_mem h, m, rfl⟩) fun _ h => exists_lift u h.1 h.2

theorem map_piece_top {u : E ⟶ F} (s : Surjective u.hom) : (piece x E b).map u.lin = piece x F b := (map_piece ..).trans (inf_eq_left.2 fun n _ => s n)

variable (E)

def pieceEquiv : piece x E b ≃ₗ[Λ] E.Part (b • x.deg) := ⟨⟨⟨fun m => ⟨m.1, m.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun m => ⟨m.1, m.2⟩, fun _ => rfl, fun _ => rfl⟩

abbrev chains : Submodule Λ (Finset σ → E) := .pi .univ fun T => piece x E (b + #T)

variable {E} in
theorem map_chains (u : E ⟶ F) : (chains x E b).map (u.lin.compLeft _) = chains x F b ⊓ (u.lin.compLeft _).range := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun m h => ⟨fun T t => u.mod.map_mem (h T t), m, rfl⟩) ?_
  rintro _ ⟨h, m, rfl⟩
  choose c a e using fun T => exists_lift u (h T trivial) ⟨m T, rfl⟩
  exact ⟨c, fun T _ => a T, funext e⟩

variable [BigLength Λ]

def len : ℝ := rlen Λ (piece x E b)

def null : ℝ := rlen Λ ↥(piece x E b ⊓ (mulBy x E j).ker)

theorem len_tw : len x (tw x E c) b = len x E (b + c) := relLength_eq (piece_tw ..)
theorem null_tw : null x (tw x E c) j b = null x E j (b + c) := relLength_eq (congrArg (· ⊓ _) (piece_tw x E b c))

theorem len_le_of_injective {E : X.Rep Λ} {u : E ⟶ F} (i : Injective u.hom) : moduleLength Λ (piece x E b) ≤ moduleLength Λ (piece x F b) :=
  moduleLength_le_of_injective (u.lin.restrict fun _ => u.mod.map_mem) fun _ _ e => Subtype.ext (i congr(($e).1))

theorem len_le_of_surjective {E : X.Rep Λ} {u : E ⟶ F} (s : Surjective u.hom) : moduleLength Λ (piece x F b) ≤ moduleLength Λ (piece x E b) :=
  map_piece_top x b s ▸ moduleLength_map_le ..

section
variable [LinearOrder σ]

def defect : ℝ := (axial x E).defect b

theorem defect_tw : defect x (tw x E c) b = defect x E (b + c) := by
  have : (axial x (tw x E c)).chains b = (axial x E).chains (b + c) := congrArg (Submodule.pi _) (funext fun T => (piece_tw ..).trans (congrArg _ (add_right_comm ..)))
  exact congrArg (fun A : Submodule Λ (Finset σ → E) => rlen Λ A - 2 * rlen Λ (A.map (kos (mulBy x E)))) this

omit [BigLength Λ]

theorem kos_eq (c) : kos (mulBy x E) c = Koszul.d x.val c := funext (Jets.kos_apply _ c)

abbrev cycles := chains x E b ⊓ (kos (mulBy x E)).ker
abbrev bounds := (chains x E b).map (kos (mulBy x E))

theorem bounds_le : bounds x E b ≤ cycles x E b := Submodule.map_le_iff_le_comap.2 fun c h => by
  refine ⟨fun T _ => ?_, by simp [kos_eq]⟩
  rw [Jets.kos_apply]
  exact sum_mem fun j m => zsmul_mem (smul_mem_piece j (h _ trivial) (by rw [← card_erase_add_one m]; omega)) _

variable {x E b} in
theorem smul_cycle {c} (h : c ∈ cycles x E b) : x.val j • c ∈ bounds x E (b + 1) := by
  refine ⟨Koszul.contract j c, fun T _ => ?_, funext fun T => ?_⟩
  · unfold Koszul.contract
    split_ifs with m
    exacts [zero_mem _, zsmul_mem (by simpa [m, ← add_assoc, add_right_comm b 1] using h.1 (insert j T) trivial) _]
  · have := Koszul.d_contract x.val j c T
    rw [← kos_eq x E c, h.2] at this
    simpa [kos_eq, Koszul.contract] using this

variable {E} in
theorem kos_comp (u : E ⟶ F) : u.lin.compLeft _ ∘ₗ kos (mulBy x E) = kos (mulBy x F) ∘ₗ u.lin.compLeft _ :=
  LinearMap.ext fun c => by simp only [LinearMap.comp_apply, kos_eq]; exact (Koszul.d_comp x.val u.hom c).symm

end

variable [∀ b, FinLen Λ (piece x E b)] [∀ b, FinLen Λ (piece x F b)] [∀ b, FinLen Λ (piece x G b)]

theorem null_le_len : null x E j b ≤ len x E b := realLength_mono inf_le_left

theorem len_le_null : len x E b ≤ null x E j b + len x E (b + 1) :=
  (rlen_eq_rlen_inf_ker_add_rlen_map _ (mulBy x E j)).trans_le (add_le_add le_rfl (realLength_mono (Submodule.map_le_iff_le_comap.2 fun _ h => smul_mem_piece j h)))

theorem len_eq_null (h : piece x E (b + 1) ≤ (piece x E b).map (mulBy x E j)) : len x E b = null x E j b + len x E (b + 1) :=
  (len_le_null ..).antisymm ((add_le_add le_rfl (realLength_mono h)).trans (rlen_eq_rlen_inf_ker_add_rlen_map _ (mulBy x E j)).ge)

variable {E}

theorem Short.len (h : Short E F G) : len x F b = len x E b + len x G b := by
  obtain ⟨u, v, i, e, s⟩ := h
  rw [Fibre.len, rlen_eq_rlen_inf_ker_add_rlen_map _ v.lin, map_piece_top x b s, show v.lin.ker = u.lin.range from SetLike.ext e, ← map_piece, realLength_map u.lin i]
  rfl

theorem Short.null_le (h : Short E F G) : null x E j b ≤ null x F j b := by
  obtain ⟨u, -, i, -⟩ := h
  exact (realLength_map u.lin i).ge.trans <| realLength_mono <| Submodule.map_le_iff_le_comap.2 fun m h =>
    ⟨u.mod.map_mem h.1, (u.hom.map_smul _ m).symm.trans ((congrArg u.hom h.2).trans u.hom.map_zero)⟩

theorem Short.conull_le (h : Short E F G) : null x G j b + Fibre.len x G (b + 1) - Fibre.len x G b ≤ null x F j b + Fibre.len x F (b + 1) - Fibre.len x F b := by
  obtain ⟨-, v, -, -, s⟩ := h
  have := rlen_map_sub_rlen_map_le v.lin (A := (piece x F b).map (mulBy x F j)) (B := piece x F (b + 1)) (Submodule.map_le_iff_le_comap.2 fun _ h => smul_mem_piece j h)
  rw [← Submodule.map_comp, show v.lin ∘ₗ mulBy x F j = mulBy x G j ∘ₗ v.lin from LinearMap.ext (v.hom.map_smul _), Submodule.map_comp,
    map_piece_top x _ s, map_piece_top x _ s] at this
  unfold null Fibre.len
  linarith [rlen_eq_rlen_inf_ker_add_rlen_map (piece x F b) (mulBy x F j), rlen_eq_rlen_inf_ker_add_rlen_map (piece x G b) (mulBy x G j)]

variable [Fintype σ]

theorem relLength_chains : rlen Λ (chains x E b) = ∑ T : Finset σ, len x E (b + #T) := realLength_pi _

variable [LinearOrder σ] (E)

theorem defect_eq : defect x E b = rlen Λ (cycles x E b) - rlen Λ (bounds x E b) := by
  change rlen Λ (chains x E b) - 2 * rlen Λ (bounds x E b) = _
  linarith [rlen_eq_rlen_inf_ker_add_rlen_map (chains x E b) (kos (mulBy x E))]

theorem defect_nonneg : 0 ≤ defect x E b := (sub_nonneg.2 (realLength_mono (bounds_le ..))).trans (defect_eq ..).ge

theorem defect_le_len : defect x E b ≤ ∑ T : Finset σ, len x E (b + #T) := (sub_le_self _ (mul_nonneg zero_le_two realLength_nonneg)).trans (relLength_chains x b).le

theorem defect_le_null : defect x E b ≤ ∑ T : Finset σ, (2 * null x E j (b + #T) + len x E (b + 1 + #T) - len x E (b + #T)) := by
  let Y := (mulBy x E j).compLeft (Finset σ)
  have k : rlen Λ ↥(chains x E b ⊓ Y.ker) = ∑ T : Finset σ, null x E j (b + #T) := (relLength_eq (by ext; simp [Y, forall_and, funext_iff])).trans (realLength_pi _)
  have g := rlen_map_sub_rlen_map_le (kos (mulBy x E)) (A := (chains x E b).map Y) (B := chains x E (b + 1))
    (Submodule.map_le_iff_le_comap.2 fun _ h T t => smul_mem_piece j (h T t))
  rw [← Submodule.map_comp, show kos (mulBy x E) ∘ₗ Y = Y ∘ₗ kos (mulBy x E) from
    LinearMap.ext fun c => by simp only [LinearMap.comp_apply, kos_eq]; exact (Koszul.d x.val).map_smul (x.val j) c, Submodule.map_comp] at g
  rw [defect_eq, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← k, ← relLength_chains, ← relLength_chains]
  linarith [rlen_eq_rlen_inf_ker_add_rlen_map (cycles x E b) Y, rlen_eq_rlen_inf_ker_add_rlen_map (chains x E b) Y, realLength_le (moduleLength_map_le Y (bounds x E b)),
    realLength_mono (inf_le_inf_right Y.ker (inf_le_left : cycles x E b ≤ _)),
    realLength_mono (A := (cycles x E b).map Y) (B := bounds x E (b + 1)) (Submodule.map_le_iff_le_comap.2 fun _ h => smul_cycle j h)]

variable {E}

theorem ladder {u : E ⟶ F} {v : F ⟶ G} (i : Injective u.hom) (e : Exact u.hom v.hom) (s : Surjective v.hom) :
    |defect x E b - defect x G b| ≤ defect x F b ∧ defect x F b ≤ defect x E b + defect x G b ∧
      ((∀ c ∈ cycles x E b, u.hom ∘ c ∈ bounds x F b) → defect x F b ≤ defect x G b) := by
  let U := u.lin.compLeft (Finset σ)
  let V := v.lin.compLeft (Finset σ)
  have inj : Injective U := i.comp_left
  have ex : V.ker = U.range := by ext; simp [U, V, funext_iff, e _, Classical.skolem]
  have top : (chains x F b).map V = chains x G b := (map_chains ..).trans (inf_eq_left.2 fun n _ => s.comp_left n)
  have bG : (bounds x F b).map V = bounds x G b := by rw [← Submodule.map_comp, kos_comp, Submodule.map_comp, top]
  have zE : (cycles x E b).map U = cycles x F b ⊓ V.ker := by
    rw [cycles, ← LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.2 inj), kos_comp, LinearMap.ker_comp, ← Submodule.map_inf_eq_map_inf_comap,
      map_chains, ex, inf_right_comm]
  have bE : (bounds x E b).map U ≤ bounds x F b ⊓ V.ker := le_inf (by
    rw [← Submodule.map_comp, kos_comp, Submodule.map_comp, map_chains]; exact Submodule.map_mono inf_le_left) (ex ▸ LinearMap.map_le_range)
  have c : rlen Λ (chains x F b) = rlen Λ (chains x E b) + rlen Λ (chains x G b) := by
    simp only [relLength_chains, Short.len x _ ⟨u, v, i, e, s⟩, sum_add_distrib]
  have h1 := realLength_mono (A := (cycles x F b).map V) (B := cycles x G b) <| Submodule.map_le_iff_le_comap.2 fun c h =>
    ⟨top.le ⟨c, h.1, rfl⟩, (LinearMap.congr_fun (kos_comp x v) c).symm.trans ((congrArg V h.2).trans V.map_zero)⟩
  have h2 := realLength_mono (Submodule.map_mono (f := V) (bounds_le x F b))
  have h3 := realLength_mono (inf_le_inf_right V.ker (bounds_le x F b))
  have h4 := (realLength_map U inj).ge.trans (realLength_mono bE)
  have h5 := (realLength_map U inj).symm.trans (relLength_eq zE)
  have h6 := relLength_eq bG
  have h7 := rlen_eq_rlen_inf_ker_add_rlen_map (cycles x F b) V
  have h8 := rlen_eq_rlen_inf_ker_add_rlen_map (bounds x F b) V
  rw [rlen_eq_rlen_inf_ker_add_rlen_map (chains x F b) (kos (mulBy x F)), rlen_eq_rlen_inf_ker_add_rlen_map (chains x E b) (kos (mulBy x E)), rlen_eq_rlen_inf_ker_add_rlen_map (chains x G b) (kos (mulBy x G))] at c
  simp only [defect_eq, abs_le]
  refine ⟨⟨by linarith, by linarith⟩, by linarith, fun h => ?_⟩
  linarith [realLength_mono (B := bounds x F b ⊓ V.ker) (le_inf (zE.ge.trans (Submodule.map_le_iff_le_comap.2 h)) inf_le_right)]

theorem Short.defect : Short E F G → |defect x E b - defect x G b| ≤ defect x F b ∧ defect x F b ≤ defect x E b + defect x G b :=
  fun ⟨_, _, i, e, s⟩ => (ladder x b i e s).imp_right And.left

theorem defect_le_quot (i : Injective (mulTo x E j).hom) {v : E ⟶ G} (e : Exact (mulTo x E j).hom v.hom) (s : Surjective v.hom) : defect x E b ≤ defect x G b := by
  have (b : ℤ) : FinLen Λ (piece x (tw x E (-1)) b) := .of_le (moduleLength_mono (M := E) (piece_tw x E b (-1)).le)
  refine (ladder x b i e s).2.2 fun c h => ?_
  have := smul_cycle (x := x) (E := E) (b := b - 1) j (c := c) ⟨fun T t => by simpa [piece, sub_smul, add_smul, sub_eq_add_neg, add_right_comm] using h.1 T t, h.2⟩
  rwa [sub_add_cancel] at this

theorem Short.len_succ_le (h : Short E F G) :
    Fibre.len x G (b + Fintype.card σ) ≤ Fibre.defect x F b + Fintype.card σ * Fibre.len x G (b + Fintype.card σ - 1) := by
  obtain ⟨-, v, -, -, s⟩ := h
  let p : (Finset σ → F) →ₗ[Λ] G := v.lin ∘ₗ .proj univ
  let q : (σ → G) →ₗ[Λ] G := ∑ j, Koszul.sign j univ • mulBy x G j ∘ₗ .proj j
  have a : piece x G (b + Fintype.card σ) ≤ (cycles x F b).map p := fun n hn => by
    obtain ⟨m, h, rfl⟩ := exists_lift v hn (s n)
    refine ⟨Pi.single univ m, ⟨fun T _ => ?_, funext fun T => (Jets.kos_apply ..).trans (sum_eq_zero fun j _ => ?_)⟩, by simp [p]⟩
    · by_cases e : T = univ <;> simp [e, h]
    · rw [Pi.single_eq_of_ne (fun e : T.erase j = univ => notMem_erase j T (e ▸ mem_univ j)), map_zero, smul_zero]
  have c : (bounds x F b).map p ≤ (Submodule.pi .univ fun _ : σ => piece x G (b + Fintype.card σ - 1)).map q := by
    rintro _ ⟨_, ⟨c, h, rfl⟩, rfl⟩
    refine ⟨fun j => v (c (univ.erase j)), fun j _ => v.mod.map_mem ?_, by simp [p, q, Jets.kos_apply, mulBy]⟩
    rw [← card_univ, ← card_erase_add_one (mem_univ j), Nat.cast_succ, ← add_assoc, add_sub_cancel_right]
    exact h _ trivial
  have := ((realLength_mono c).trans (realLength_le (moduleLength_map_le ..))).trans (realLength_pi _).le
  rw [sum_const, nsmul_eq_mul, card_univ] at this
  rw [defect_eq]
  unfold Fibre.len
  linarith [rlen_map_sub_rlen_map_le p (bounds_le x F b), realLength_mono a]

end GaussianVarieties.Fibre
