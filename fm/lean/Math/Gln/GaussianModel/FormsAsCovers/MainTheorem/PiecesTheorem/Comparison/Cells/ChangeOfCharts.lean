import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Cells.SumOfTwists
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.LocalSummand
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.GenericModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.ComparisonRank

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Model Matrix RamanujanBound Tests.Filtration
open Grand.Limit (Divisors)

local notation "Cvx" => Grand.Limit.IsConvex
variable {K₀ K P α β : Type} [OpField K₀] [OpField K] [Fintype α] [Fintype β] {𝓡 : Subring K₀} [Divisors P] {d : ℕ} {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex}
  {n n' : Deg H → ℕ} {a b : Deg H} {M : GrMod (𝕐.all.deg H) (ModuleCat.{0} K₀ᵐᵒᵖ)} {V : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)}

namespace Strong
variable {S : Acts 𝓡 𝕐 n} {S' : Acts 𝓡 𝕐 n'} {ψ : 𝓡 →+* K}

variable (S S') in
structure Acts.Iso where
  hom {a : Deg H} : Cvx a.1 → Matrix (Fin (n' a)) (Fin (n a)) 𝓡
  inv {a : Deg H} : Cvx a.1 → Matrix (Fin (n a)) (Fin (n' a)) 𝓡
  comm {a b : Deg H} (p : Cvx a.1) (q : Cvx b.1) {s} : s ∈ 𝕐.all.sec ↑(b - a) → hom q * S a b s = S' a b s * hom p
  one {a : Deg H} (p : Cvx a.1) : hom p * S a a 1 = hom p
  inv_hom {a : Deg H} (p : Cvx a.1) : inv p * hom p = S a a 1
  hom_inv {a : Deg H} (p : Cvx a.1) : hom p * inv p = S' a a 1

theorem Acts.Iso.back (φ : S.Iso S') (I : Chart S ψ V) (p : Cvx a.1) (v) : I.ι p v = (φ.inv p).map ψ *ᵥ (φ.hom p).map ψ *ᵥ I.ι p v := by
  rw [mulVec_mulVec, ← Matrix.map_mul, φ.inv_hom]; simpa [V.act_one] using I.comm p p (x := 1) (by simpa using SetLike.one_mem_graded (𝕐.all.deg H)) v

def Chart.along (I : Chart S ψ V) (φ : S.Iso S') : Chart S' ψ V where
  ι p := Mx.lin ((φ.hom p).map ψ) ∘ₗ I.ι p
  inj p v w e := I.inj p ((φ.back I p v).trans ((congrArg _ e).trans (φ.back I p w).symm))
  comm p q x m v := show _ *ᵥ I.ι q _ = _ *ᵥ _ *ᵥ I.ι p v by rw [I.comm p q m, mulVec_mulVec, mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul, φ.comm p q (value_mem m)]

theorem Chart.IsFull.along {I : Chart S ψ V} (h : I.IsFull) (φ : S.Iso S') : (I.along φ).IsFull := fun {a} p v => (h p ((φ.inv p).map ψ *ᵥ v)).imp fun w e =>
  show _ *ᵥ I.ι p w = _ by rw [e, mulVec_mulVec, mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul, φ.one, φ.hom_inv]

theorem Chart.special_along (splits : Splits 𝓡) (J : Chart S 𝓡.subtype M) (ρ : Rep K 𝓡) (I : Chart S ρ.ψ V) (φ : S.Iso S') (X) :
    (J.along φ).special splits ρ (I.along φ) X = J.special splits ρ I X := by
  have key {n n'} {S : Acts 𝓡 𝕐 n} {S' : Acts 𝓡 𝕐 n'} {J : Chart S 𝓡.subtype M} {J' : Chart S' 𝓡.subtype M} {I : Chart S ρ.ψ V} {I' : Chart S' ρ.ψ V}
      (h : ∀ {a : Deg H} (p : Cvx a.1), Chart.Match J J' ρ I I' p p (CategoryTheory.CategoryStruct.id _) (CategoryTheory.CategoryStruct.id _)) :
      J.special splits ρ I X ≤ J'.special splits ρ I' X := fun a v m => by
    simp only [Chart.special, Submodule.mem_iInf]
    exact fun b q x k => (J'.row_special splits ρ I' q).le ((h q).keeps splits (X := X) (Y := X) le_rfl ((J.special splits ρ I X).keeps k m))
  exact part_ext (key fun p => ⟨φ.inv p, φ.back J p, φ.back I p⟩) (key fun p => ⟨φ.hom p, fun _ => rfl, fun _ => rfl⟩)

variable (J : Chart S 𝓡.subtype M) (Z : ∀ a : Deg H, Submodule K₀ᵐᵒᵖ (Fin (n a) → K₀))

def Chart.part : Generic.Part M where
  row a := ⨅ (b : Deg H) (q : Cvx b.1) (x ∈ 𝕐.all.deg H (b - a)), (Z b).comap (J.ι q ∘ₗ (M.act a b x).hom)
  keeps a b x m v l := by
    simp only [Submodule.mem_comap, Submodule.mem_iInf] at l ⊢
    exact fun c q y k => by have := l c q _ (Generic.mul_mem_sub m k); rwa [Generic.act_comp M m] at this

theorem Chart.row_part (keeps : ∀ {a b : Deg H} {s}, Cvx a.1 → Cvx b.1 → s ∈ 𝕐.all.sec ↑(b - a) → ∀ v ∈ Z a, (S a b s).map 𝓡.subtype *ᵥ v ∈ Z b) (p : Cvx a.1) :
    (J.part Z).row a = (Z a).comap (J.ι p) := SetLike.ext fun v => by
  simp only [Chart.part, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.comp_apply]
  exact ⟨fun h => by simpa [M.act_one] using h a p 1 (by simpa using SetLike.one_mem_graded (𝕐.all.deg H)), fun h b q x m => J.comm p q m v ▸ keeps p q (value_mem m) _ h⟩

namespace Pole
variable (Φ : Pole 𝕐.all H) (X : Generic.Part M)

theorem sec_pow (a : Deg H) (w : ℕ) : (Φ.y ^ w).1 ∈ 𝕐.all.sec ↑(a + w • Φ.g - a) := by
  rw [add_sub_cancel_left]
  induction w with
  | zero => rw [pow_zero]; exact 𝕐.all.one (zero_nsmul Φ.g).ge
  | succ w h => rw [pow_succ, succ_nsmul]; exact 𝕐.all.mul h Φ.mem

def poleSaturation : Generic.Part M where
  row a :=
    { carrier := {v | ∀ᶠ w : ℕ in atTop, step M a (a + w • Φ.g) (Φ.y ^ w).1 v ∈ X.row _}
      zero_mem' := by simp
      add_mem' x y := (Eventually.and x y).mono fun _ m => by rw [map_add]; exact add_mem m.1 m.2
      smul_mem' c _ x := Eventually.mono x fun _ m => by rw [LinearMap.map_smul]; exact Submodule.smul_mem _ c m }
  keeps a b x m v l := Eventually.mono l fun w k => by
    have mem : 𝕐.all.value x ∈ 𝕐.all.sec ↑(b + w • Φ.g - (a + w • Φ.g)) := by rw [add_sub_add_right_eq_sub]; exact value_mem m
    refine Set.mem_of_eq_of_mem (.trans ?_ (step_step (Φ.sec_pow a w) mem v).symm) (X.keeps (of_mem ..) k)
    rw [Subring.mem_center_iff.1 (Φ.y ^ w).2, ← step_step (value_mem m) (Φ.sec_pow b w)]
    exact congrArg (fun x => step M _ _ _ (M.act a b x v)) (of_value m).symm

theorem shuts_saturation : Shuts Φ (Φ.poleSaturation X) := fun b w v h => by
  change ∀ᶠ _ in _, _
  rw [← map_add_atTop_eq_nat w, eventually_map]
  exact Eventually.mono h fun k m => by
    rw [step_step (Φ.sec_pow ..) (Φ.sec_pow ..), ← Subring.coe_mul, ← pow_add, add_assoc, ← add_nsmul, add_comm w] at m; exact m

theorem mem_row_saturation_iff {v} : v ∈ (Φ.poleSaturation X).row a ↔ ∃ w : ℕ, step M a (a + w • Φ.g) (Φ.y ^ w).1 v ∈ X.row _ :=
  ⟨(Eventually.exists ·), fun ⟨w, m⟩ => Φ.shuts_saturation X a w v (Eventually.of_forall fun _ => X.keeps (of_mem ..) m)⟩

theorem row_saturation_eq (h : ∀ (w : ℕ) v, step M a (a + w • Φ.g) (Φ.y ^ w).1 v ∈ X.row _ → v ∈ X.row a) : (Φ.poleSaturation X).row a = X.row a :=
  le_antisymm (fun _ m => (Eventually.exists m).elim (h · _)) fun _ m => Eventually.of_forall fun _ => X.keeps (of_mem ..) m

end Strong.Pole

variable {B : Ground} {A : B.Tame tripleUltrafilter} {R Q : Inner 𝕐 H A} (h : B.SplitsAt tripleUltrafilter) (J : Site ↪ Site)

def Inner.Iso.acts (φ : R.Iso Q) : (Q.acts h J).Iso (R.acts h J) :=
  let up {R Q : Inner 𝕐 H A} (f : R.Map Q) {a : Deg H} (p : Cvx a.1) : Matrix _ _ h.ring := .of fun i j => ⟨A.ι (f.app a i j), h.mem_ring.2 (f.isLocal i j p).1⟩
  have inj {α β : Type} := Matrix.map_injective (m := α) (n := β) h.ring.subtype_injective
  have one {R Q : Inner 𝕐 H A} {f : R.Map Q} {g : Q.Map R} {a : Deg H} (p : Cvx a.1) (e : g.app a * f.app a = R.act a a 1) : up g p * up f p = R.acts h J a a 1 :=
    inj (Matrix.map_mul.trans ((Matrix.map_mul (f := A.ι.toRingHom)).symm.trans (.trans (congrArg (Matrix.map · A.ι) (e.trans (congrArg (R.act a a) (funext fun _ => (map_one _).symm))))
      (R.gives h J p p (𝕐.all.one (by simp))).symm)))
  ⟨up φ.inv, up φ.hom, fun p q _ m => inj <| by
    beta_reduce; rw [Matrix.map_mul, Matrix.map_mul, Q.gives h J p q m, R.gives h J p q m]
    exact (Matrix.map_mul (f := A.ι.toRingHom)).symm.trans ((congrArg (Matrix.map · A.ι) (φ.inv.comm ⟨p, q, fun _ => move_mem J m⟩)).trans (Matrix.map_mul (f := A.ι.toRingHom))),
    fun {a} p => inj <| by
      beta_reduce; rw [Matrix.map_mul, Q.gives h J p p (𝕐.all.one (by simp))]
      exact (Matrix.map_mul (f := A.ι.toRingHom)).symm.trans (congrArg (Matrix.map · A.ι) ((congrArg (φ.inv.app a * Q.act a a ·) (funext fun _ => map_one _)).trans (φ.inv.one p))),
    fun p => one p (φ.hom_inv p), fun p => one p (φ.inv_hom p)⟩

def Strong.Acts.Iso.congr {S T : Acts 𝓡 𝕐 n} {S' : Acts 𝓡 𝕐 n'} (φ : S.Iso S') (e : ∀ {a b : Deg H} {s}, Cvx a.1 → Cvx b.1 → s ∈ 𝕐.all.sec ↑(b - a) → S a b s = T a b s) : T.Iso S' :=
  have one {a : Deg H} (p : Cvx a.1) := e p p (𝕐.all.one (by simp))
  ⟨φ.hom, φ.inv, fun p q _ m => e p q m ▸ φ.comm p q m, fun p => one p ▸ φ.one p, fun p => one p ▸ φ.inv_hom p, φ.hom_inv⟩

end FormsAsCovers.Summit.Prime
