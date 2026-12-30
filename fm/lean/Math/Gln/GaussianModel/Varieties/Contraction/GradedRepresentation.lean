import Gln.GaussianModel.Varieties.Contraction.CurveKernel
import Gln.GaussianModel.Varieties.Contraction.ConvolutionTest
import Gln.GaussianModel.Varieties.Transfer.NeumannRanks
import Gln.GaussianModel.Varieties.Fibre.ReductionModPrime

set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianVarieties.Contract
open Module RamanujanBound Function Finset TensorProduct Local Local.Value
open Jets (rlen)

attribute [local irreducible] Value.eval Value.pure Value.map Mod.tensAct Value.sub Value.part Value.mark

variable {A Λ J α : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] {v : Place A} [Ring Λ] [BigLength Λ] [Fintype J] [Fintype α] {T : Blocks}
  (Z : Variety A) [e : Embedded Z T] [Jets.Base Z] {𝔣 : v.Frame} [v.Has 𝔣]

instance instFreeA : Module.Free A Z.A := .of_equiv (DirectSum.decomposeLinearEquiv Z.deg).symm

variable (v Λ) in
abbrev Place.Fixed := v.Mod Λ ((Layout.fixed v.toLocal T).integral Z)

variable {Z}

def comb (m : J → 𝔣.Mat fun _ => A) (f : J → Z.A) : 𝔣.Mat fun _ => Z.A := fun i => .of fun p q => ∑ j, m j i p q • f j

theorem exists_comb' {n : ℤ} {m : 𝔣.Mat _} (h : Entries (fun _ => Z.deg (n • e.unit 1)) m) : ∃ (r : ℕ) (k : Fin r → _) (f : _), (∀ j, f j ∈ Z.deg (n • e.unit 1)) ∧ comb k f = m :=
  let b := finBasis A (Z.deg (n • e.unit 1))
  ⟨_, fun j i p q => b.repr ⟨_, h i p q⟩ j, (b ·), (b · |>.2), funext₃ fun i p q => by simpa [comb, -Basis.sum_repr] using congrArg Subtype.val (b.sum_repr ⟨_, h i p q⟩)⟩

theorem exists_comb {H} {m : 𝔣.Mat _} (a : ((Layout.fixed v.toLocal T).integral Z).Adm H) (h : Entries H m) :
    ∃ (n : ℤ) (r : ℕ) (k : Fin r → _) (f : _), (∀ j, f j ∈ Z.deg (n • e.unit 1)) ∧ comb k f = m := a.imp fun _ l => exists_comb' (h.mono l)

theorem act_comb (M : v.Fixed Λ Z) {n : ℤ} {y : J → _} (m : ∀ j, y j ∈ Z.deg (n • e.unit 1)) (k) : M.act (𝔣.ker (comb k y)) = ∑ j, M.op (v.mat 𝔣 (k j)) * M.smul fun _ => y j := by
  have a : ((Layout.fixed v.toLocal T).integral Z).Adm fun _ => Z.deg (n • e.unit 1) := ⟨n, le_rfl⟩
  simp only [M.smul_eq 𝔣, ← M.act_scalar, ← M.act_mul (Bounds.one _) a (.scalar _) (.diagonal fun _ => m _)]
  rw [← M.act_sum _ (Bounds.mul _ (Bounds.one _) a) fun j => .mul (.scalar _) (.diagonal fun _ => m _)]
  congr 2; ext; simp [comb, Matrix.sum_apply, Algebra.smul_def]

theorem maps_of_const {M : v.Fixed Λ Z} {N N'} {n : ℤ} (w : M.Whole N') (h : ∀ y ∈ Z.deg (n • e.unit 1), ∀ q ∈ N, M.smul (fun _ => y) q ∈ N') :
    M.Maps (fun _ => Z.deg (n • e.unit 1)) N N' := fun _ _ _ k q l => by
  obtain ⟨r, k, y, m, rfl⟩ := exists_comb' k
  rw [act_comb M m, LinearMap.sum_apply]; exact sum_mem fun j _ => w _ _ (h _ (m j) q l)

theorem hom_of_const {M M' : v.Fixed Λ Z} {f} (l : M.Linear M'.toValue f) (h : ∀ n : ℤ, ∀ y ∈ Z.deg (n • e.unit 1), ∀ q, f (M.smul (fun _ => y) q) = M'.smul (fun _ => y) (f q)) :
    M.Hom M' f := ⟨l.hom, fun a k q => by obtain ⟨n, r, k, y, m, rfl⟩ := exists_comb a k; simp [act_comb _ m, l _, h n _ (m _)]⟩

section
variable (Q : v.Value Λ) (ρ : Z.A →+* End Λ Q) (sc : ∀ a, ρ (algebraMap A _ a) = Q.scalar (algebraMap A _ a))

def constAct (k : ∀ i, v.Ω i → v.Ω i → Z.A) : End Λ Q := ∑ᶠ p, Q.op (v.act fun i x y => (Free.chooseBasis A Z.A).repr (k i x y) p) * ρ (Free.chooseBasis A Z.A p)

include sc in
theorem constAct_comb (m : J → 𝔣.Mat _) (f) : constAct Q ρ (𝔣.ker (comb m f)) = ∑ j, Q.op (v.mat 𝔣 (m j)) * ρ (f j) := by
  unfold constAct
  generalize Free.chooseBasis A Z.A = b
  have c a : Q.op (v.mat 𝔣 (algebraMap A _ a)) = ρ (algebraMap A _ a) :=
    (congrArg Q.op ((congrArg v.act (Frame.ker_diagonal 𝔣 .one fun _ => a)).trans (v.mat_const a))).trans (sc a).symm
  have k p : v.act (fun i x y => b.repr (𝔣.ker (comb m f) i x y) p) = v.mat 𝔣 (∑ j, m j * algebraMap A _ (b.repr (f j) p)) := congrArg v.act <| by
    ext; simp only [Frame.ker, ← Algebra.commutes, ← Algebra.smul_def]; split <;> simp [comb, Matrix.sum_apply, mul_comm]
  simp only [k, map_sum, map_mul, c, sum_mul, mul_assoc]
  rw [finsum_sum_comm _ _ fun j _ => (b.repr (f j)).support.finite_toSet.subset fun p => by simp +contextual [not_imp_not]]
  refine sum_congr rfl fun j _ => (finsum_eq_sum_of_support_subset (s := (b.repr (f j)).support) _ fun p => by simp +contextual [not_imp_not]).trans ?_
  simp only [← mul_sum, ← map_mul, ← map_sum, ← Algebra.smul_def]; exact congrArg (_ * ρ ·) (b.linearCombination_repr _)

abbrev Local.Value.withRing (comm : ∀ y o, Commute (ρ y) (Q.op o)) : v.Fixed Λ Z where
  toValue := Q
  act := constAct Q ρ
  act_add a h k := by
    obtain ⟨⟨-, _, m, f, -, rfl⟩, -, _, n, g, -, rfl⟩ := And.intro (exists_comb a h) (exists_comb a k)
    simp [show comb m f + comb n g = comb (Sum.elim m n) (Sum.elim f g) by ext; simp [comb], constAct_comb Q ρ sc]
  act_mul a b h k := by
    obtain ⟨⟨-, _, m, f, -, rfl⟩, -, _, n, g, -, rfl⟩ := And.intro (exists_comb a h) (exists_comb b k)
    have : comb m f * comb n g = comb (fun j : _ × _ => m j.1 * n j.2) fun j => f j.1 * g j.2 := by
      ext; simp only [comb, Pi.mul_apply, Matrix.mul_apply, Matrix.of_apply, sum_mul_sum, smul_mul_smul_comm, sum_smul]
      exact (sum_congr rfl fun _ _ => (Fintype.sum_prod_type' _).symm).trans sum_comm
    simp [this, constAct_comb Q ρ sc, sum_mul_sum, Fintype.sum_prod_type, (comm ..).mul_mul_mul_comm]
  act_scalar m := by
    simp [show (fun i => (m i).map (algebraMap A Z.A)) = comb (fun _ : Unit => m) 1 by ext; simp [comb, Algebra.smul_def], constAct_comb Q ρ sc]
  act_shift a h x := by
    obtain ⟨-, _, m, f, -, rfl⟩ := exists_comb a h
    rw [constAct_comb Q ρ sc]
    exact LinearMap.congr_fun (Commute.sum_left univ _ _ fun j _ => ((v.mat_shift _ (m j) x).map Q.op).mul_left (comm (f j) _))

end

variable (v Λ) in
structure Scalars (r : ℝ) : Type 1 where
  R : Type
  [ring : Ring R]
  [algebra : Algebra Qbar R]
  [big : BigLength R]
  o : v.O →ₐ[Qbar] R
  l : Λ →+* R
  comm (x c) : Commute (o x) (l c)
  kill : o v.π = 0
  generate {P : R → Prop} : (∀ x c, P (o x * l c)) → (∀ x y, P x → P y → P (x + y)) → ∀ x, P x
  len {M M' : Type} [AddCommGroup M] [Module Λ M] [AddCommGroup M'] [Module R M'] (f : M ≃+ M') : (∀ c m, f (c • m) = l c • f m) →
    (FinLen Λ M ↔ FinLen R M') ∧ rlen Λ M = rlen R M' * r
  lift (Q : v.Value Λ) : Q.op v.π = 0 → ∃ ρ : R →+* End ℤ Q, (∀ x q, ρ (o x) q = Q.op x q) ∧ ∀ c q, ρ (l c) q = c • q

attribute [instance] Scalars.ring Scalars.algebra Scalars.big

theorem nonempty_scalars {r} (p : 0 < r) : Nonempty (Scalars Λ v r) := by
  let I := (TwoSidedIdeal.span {v.π}).asIdeal
  obtain ⟨b, h⟩ := Transfer.exists_length (Algebra.TensorProduct.includeRight (R := ℤ) (A := v.O ⧸ I) (B := Λ)).toRingHom
  refine ⟨{ R := (v.O ⧸ I) ⊗[ℤ] Λ
            big := { elen M := .ofReal r⁻¹ * b.elen M
                     elength_zero z := by rw [b.elength_zero z, mul_zero]
                     elength_add S k := by rw [b.elength_add S k, mul_add]
                     elength_le_iSup_fg M := by simp only [← ENNReal.mul_iSup]; gcongr; exact b.elength_le_iSup_fg M
                     elength_le_iSup_quot := by intros; simp only [← ENNReal.mul_iSup]; gcongr; apply b.elength_le_iSup_quot <;> assumption
                     elength_limOne_le := by intros; simp only [ENNReal.tsum_mul_left]; gcongr; apply b.elength_limOne_le <;> assumption
                     elength_pi_le M := by rw [ENNReal.tsum_mul_left]; gcongr; exact b.elength_pi_le M }
            o := Algebra.TensorProduct.includeLeft.comp (Ideal.Quotient.mkₐ _ I), l := Algebra.TensorProduct.includeRight.toRingHom
            generate t a x := x.inductionOn (Ideal.Quotient.mk_surjective.forall.2 (by simpa using t)) a
            comm := by simp [commute_iff_eq], kill := ?_, len := fun f k => ?_, lift := fun Q z => ?_ }⟩
  · simp [Ideal.Quotient.eq_zero_iff_mem.2 (show v.π ∈ I from TwoSidedIdeal.subset_span rfl)]
  · have f {Λ M : Type} [Ring Λ] {_ : BigLength Λ} [AddCommGroup M] [Module Λ M] : FinLen Λ M ↔ moduleLength Λ M ≠ ⊤ := ⟨(·.1), .mk⟩
    rw [f, f, rlen, h _ k]
    exact ⟨show _ ↔ _ * _ ≠ ⊤ by simp [ENNReal.mul_eq_top, p, moduleLength], show _ = (_ * _ : ENNReal).toReal * r by simp [p.le, moduleLength]; field_simp⟩
  · let ρ := Ideal.Quotient.lift I ((toModuleEnd ℤ Q).comp Q.op) fun x m => by
      rw [RingHom.comp_apply, (TwoSidedIdeal.mem_ker _).1 (TwoSidedIdeal.span_le.2 (by simpa [TwoSidedIdeal.mem_ker]) m : x ∈ TwoSidedIdeal.ker Q.op), map_zero]
    exact ⟨(Algebra.TensorProduct.lift ρ.toIntAlgHom (Algebra.lsmul ℤ ℤ Q) (Quot.ind fun x c => LinearMap.ext ((Q.op x).map_smul c))).toRingHom, fun x q => congrArg (Q.op x) (one_smul Λ q),
      fun c q => LinearMap.congr_fun Q.op.map_one (c • q)⟩

namespace Scalars
variable {r : ℝ} (s : Scalars Λ v r) (Z) {Y : Variety Qbar} [e' : Embedded Y T] (E F : Y.Rep s.R)

def value (M : Type) [AddCommGroup M] [Module s.R M] : v.Value Λ :=
  letI := Module.compHom M s.l
  letI := Module.compHom M s.o.toRingHom
  haveI : SMulCommClass v.O Λ M := ⟨fun x c m => show s.o x • s.l c • m = s.l c • s.o x • m by rw [smul_smul, s.comm, mul_smul]⟩
  ⟨M, toModuleEnd Λ M⟩

def ringAct : Z.A →+* End Λ (s.value E) := RingHom.comp (β := Y.A)
  { toFun y := ⟨⟨fun m : E => (y • m : E), smul_add (A := E) y⟩, fun c (m : E) => (smul_comm (s.l c) y m).symm⟩
    map_one' := LinearMap.ext fun m : E => one_smul Y.A m
    map_mul' x y := LinearMap.ext fun m : E => mul_smul x y m
    map_zero' := LinearMap.ext fun m : E => zero_smul Y.A m
    map_add' x y := LinearMap.ext fun m : E => add_smul x y m } (e.change e').ring

theorem ringAct_scalar (a) : s.ringAct Z E (algebraMap A _ a) = (s.value E).scalar (algebraMap A _ a) := LinearMap.ext fun m : E =>
  show (e.change e').ring (algebraMap A _ a) • m = s.o (algebraMap Qbar _ (algebraMap A _ a)) • m by
    rw [Variety.Map.Linear.commutes, s.o.commutes, algebraMap_smul s.R]; exact algebraMap_smul Y.A (algebraMap A Qbar a) m

def mod : v.Fixed Λ Z := (s.value E).withRing _ (s.ringAct_scalar Z E) fun y x => LinearMap.ext fun m : E => (smul_comm (s.o x) ((e.change e').ring y) m).symm

theorem mod_smul (y) (m : E) : (s.mod Z E).smul (fun _ => y) m = (e.change e').ring y • m := by
  rw [Mod.smul, show (fun _ => Matrix.diagonal fun _ => y) = comb (v := v) (𝔣 := .one) 1 fun _ : Unit => y by ext; simp [comb]]
  exact LinearMap.congr_fun ((constAct_comb _ _ (s.ringAct_scalar Z E) ..).trans (c := s.ringAct Z E y) (by simp)) m

def piece (g : ℤ) : Submodule Λ (s.mod Z E) := ⟨(Fibre.piece (e'.axes 1) E g).toAddSubmonoid, fun c _ => (Fibre.piece (e'.axes 1) E g).smul_mem (s.l c)⟩

theorem len_sub {M M' : Type} [AddCommGroup M] [Module Λ M] [AddCommGroup M'] [Module s.R M'] (f : M ≃+ M') (h : ∀ c m, f (c • m) = s.l c • f m) {N : Submodule Λ M}
    {N' : Submodule s.R M'} (k : ∀ m, m ∈ N ↔ f m ∈ N') : (FinLen Λ N ↔ FinLen s.R N') ∧ rlen Λ N = rlen s.R N' * r :=
  s.len ⟨f.subtypeEquiv k, fun _ _ => Subtype.ext (f.map_add ..)⟩ fun _ _ => Subtype.ext (h ..)

theorem len_piece (g) : (FinLen Λ (s.piece Z E g) ↔ FinLen s.R (Fibre.piece (e'.axes 1) E g)) ∧ rlen Λ (s.piece Z E g) = Fibre.len (e'.axes 1) E g * r :=
  s.len_sub (M := s.mod Z E) (M' := E) (.refl _) (fun _ _ => rfl) fun _ => .rfl

theorem flaw_piece_eq_defect_mul (g) : (Layout.fixed v.toLocal T).degreeDefect Z _ (s.piece Z E) g = Fibre.defect (e'.axes 1) E g * r := by
  have ax j (m : E) : (Layout.fixed v.toLocal T).axes Z (s.mod Z E) j m = Fibre.mulBy (e'.axes 1) E j m :=
    (s.mod_smul Z E ((e.axes 1).val j) m).trans (by rw [e.change_axes]; rfl)
  have k (c : _ → E) : Jets.kos ((Layout.fixed v.toLocal T).axes Z (s.mod Z E)) c = Jets.kos (Fibre.mulBy (e'.axes 1) E) c := funext fun U =>
    (Jets.kos_apply ..).trans ((sum_congr rfl fun j _ => congrArg (Koszul.sign j U • ·) (ax j (c (U.erase j)))).trans (Jets.kos_apply (Fibre.mulBy (e'.axes 1) E) c U).symm)
  have l {N N'} k := (s.len_sub (M := Finset (Fin (T.width + 1)) → s.mod Z E) (M' := _ → E) (.refl _) (fun _ _ => rfl) (N := N) (N' := N') k).2
  rw [Layout.degreeDefect, eq_defect (N' := s.piece Z E) (g' := g) (by simp), Fibre.defect, Jets.Axial.defect, sub_mul, mul_assoc]
  exact congrArg₂ (· - 2 * ·) (l fun _ => .rfl) (l fun _ => exists_congr fun c => and_congr .rfl (k c).congr_left)

theorem sheaf (h : ∀ g, FinLen s.R (Fibre.piece (e'.axes 1) E g)) : (Layout.fixed v.toLocal T).Sheaf Z v.π _ (s.piece Z E) := by
  have w g : (s.mod Z E).Whole (s.piece Z E g) := fun x _ => (Fibre.piece (e'.axes 1) E g).smul_mem (s.o x)
  refine ⟨fun g => ⟨w g, fun (m : E) _ => show s.o v.π • m = 0 by rw [s.kill, zero_smul], (s.len_piece Z E g).1.2 (h g)⟩, fun g n => maps_of_const (w _) fun y k m l => ?_⟩
  refine (s.mod_smul Z E y m).symm.subst (motive := (· ∈ _)) (E.smul_mem' ((e.change e').map_mem k) l ?_)
  rw [map_zsmul, e.change_unit, add_smul]; first | rfl | exact add_comm ..

variable {E F} in
def map (u : E ⟶ F) : s.mod Z E →ₗ[Λ] s.mod Z F := ⟨u.lin.toAddHom, fun c => u.lin.map_smul (s.l c)⟩

variable {E F} in
theorem linear_map (u : E ⟶ F) : (s.mod Z E).Linear _ (s.map Z u) := fun x => u.lin.map_smul (s.o x)

variable {E F} in
theorem hom_map (u : E ⟶ F) : (s.mod Z E).Hom _ (s.map Z u) := hom_of_const (s.linear_map Z u) fun _ y _ m =>
  (congrArg u.hom (s.mod_smul Z E y m)).trans ((u.hom.map_smul ..).trans (s.mod_smul Z F y _).symm)

end Scalars
end GaussianVarieties.Contract
