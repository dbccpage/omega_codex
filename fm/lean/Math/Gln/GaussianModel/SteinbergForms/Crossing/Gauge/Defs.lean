import Gln.GaussianModel.SteinbergForms.Crossing.Depth.ModuleNumbers
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.RegularModule

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lifting FilledFibreForms
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Divisor (hodge)
open Maass.Reduction.ValuationRanks.Valuations (diag)

variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {Z : Y.Pt → Bool} {S T : Set Site} {D E : Divisor n} {f g : Y.Germ}
  {ψ χ : Y.Pt → ℝ}

theorem Divisor.hodge_plus (a b) : hodge n (a + b) = hodge n a + hodge n b := by simp only [hodge, ← map_add]; congr; ext; simp
@[simp] theorem Divisor.hodge_nought : hodge n 0 = 0 := by simpa using hodge_plus (n := n) 0 0

abbrev Poles.axis (k : Fin 2) (i : Fin n) : Poles n := Pi.single k (Pi.single i 1)

namespace Fibre

variable (Y) in
def Low (ψ : Y.Pt → ℝ) (f : Y.Germ) : Prop := ∃ a : Y.Pt → Bop K, ↑a = f ∧ ∀ᶠ y in Y.gauss.mean.ae, ‖a y‖ ≤ (ℓ : ℝ) ^ (-ψ y)

omit [NeZero n]

theorem low_coe {a : Y.Pt → Bop K} : Y.Low ψ a ↔ ∀ᶠ y in Y.gauss.mean.ae, ‖a y‖ ≤ (ℓ : ℝ) ^ (-ψ y) :=
  ⟨fun ⟨_, e, h⟩ => h.mp (((Germ.coe_eq.1 e).filter_mono Y.gauss.ae_le).mono fun _ e h => e ▸ h), fun h => ⟨_, rfl, h⟩⟩

namespace Low

theorem zero : Y.Low ψ 0 := ⟨0, rfl, .of_forall fun _ => by rw [Pi.zero_apply, norm_zero]; positivity⟩

theorem add : Y.Low ψ f → Y.Low ψ g → Y.Low ψ (f + g) := by
  rintro ⟨a, rfl, h⟩ ⟨b, rfl, k⟩; exact ⟨a + b, rfl, (h.and k).mono fun _ h => (IsUltrametricDist.norm_add_le_max ..).trans (max_le h.1 h.2)⟩

theorem mul : Y.Low ψ f → Y.Low χ g → Y.Low (ψ + χ) (f * g) := by
  rintro ⟨a, rfl, h⟩ ⟨b, rfl, k⟩
  exact ⟨a * b, rfl, (h.and k).mono fun _ h => (norm_mul_le_of_le h.1 h.2).trans (by rw [← Real.rpow_add (one_pos.trans Bop.one_lt), ← neg_add]; rfl)⟩

theorem mono (h : Y.Low ψ f) (l : χ ≤ ψ) : Y.Low χ f :=
  h.imp fun _ => And.imp_right fun h => h.mono fun y h => h.trans (Real.rpow_le_rpow_of_exponent_le Bop.one_lt.le (neg_le_neg (l y)))

theorem perm (π : Equiv.Perm Site) : Y.Low ψ f → Y.Low ψ (π • f) := by rintro ⟨a, rfl, h⟩; exact ⟨π • a, rfl, by simpa using h⟩

end Low
end Fibre

variable (n) in
structure Gauge.Base where
  A : Nets (Fin 2) n
  parts : A.Parts

variable (Y Z S) in
structure Gauge.Action (A : Nets (Fin 2) n) (parts : A.Parts) where
  le : Y.sites ⊆ S
  φ : A.B →+* Y.Germ
  germ (s) : φ s ∈ Y.germs S
  mem {a s} : s ∈ A.sec a → φ s ∈ Y.sec S (hodge n a)
  unit (k i) : ∃ u : Y.Germˣ, u = φ (A.x k i) ∧ u.1 ∈ Y.sec S (Poles.axis k i).gap ∧ u⁻¹.1 ∈ Y.sec S (-(Poles.axis k i).gap)
  δ : ℝ
  pos : 0 < δ
  scalar : ∃ c : Bop K, c.On ∅ ∧ φ parts.ϖ = (fun _ : Y.Pt => c) ∧ ∀ (ι : Type) [Finite ι] (M : K.Mod ι), (diag ι (Bop.val c)).act M ≤ twist δ M
  low {p a s} : s ∈ parts.ideal p a → Y.Low (if Z · = p then δ else 0) (φ s)

variable (Y Z S) in
structure Gauge extends Gauge.Base n, Gauge.Action Y Z S A parts

structure Fibre.Arrow (Y : Fibre n K) (S : Set Site) where
  (source target : Divisor n)
  form : Y.Pt → Bop K
  mem : form ∈ Y.forms (target - source)
  off : Off Y.sites form
  on (y) : (form y).On S

namespace Fibre.Arrow
variable (b : Y.Arrow S)

theorem acts (a) : Y.Acts (b.source + hodge n a) (b.target + hodge n a) b.form := ⟨by simpa using b.mem, b.off⟩
abbrev map (a) := Y.act (b.source + hodge n a) (b.target + hodge n a) b.form
abbrev widen (l : S ⊆ T) : Y.Arrow T := { b with on y := On.mono (b.on y) l }

end Fibre.Arrow

namespace Gauge
variable (G : Gauge Y Z S) {a c : Fin 2 → ℕ} {s : G.A.B}

abbrev sides : Unit → G.A.Parts := fun _ => G.parts

abbrev narrow (le : Y.sites ⊆ T) (l : T ⊆ S) : Gauge Y Z T := { G with
  le, germ _ := Y.germs_anti l (G.germ _), mem h := Y.sec_anti l (G.mem h), unit k i := (G.unit k i).imp fun _ h => ⟨h.1, Y.sec_anti l h.2.1, Y.sec_anti l h.2.2⟩ }

theorem mem_hom (D) (h : s ∈ G.A.hom a c) : G.φ s ∈ Y.sec S (D + hodge n c - (D + hodge n a)) := by
  obtain rfl | ⟨d, rfl, m⟩ := Lifting.Forms.hom_cases h
  exacts [by simp, by simpa [Divisor.hodge_plus] using G.mem m]

abbrev rep (D : Divisor n) : Lifting.Rep K G.A.degrees fun a => Fin (Y.dim (D + hodge n a)) where
  act _ _ s := Y.actGerm _ _ (G.φ s)
  act_add h k := (congrArg _ (map_add ..)).trans (Y.actGerm_add (Y.sec_anti G.le (G.mem_hom D h)) (Y.sec_anti G.le (G.mem_hom D k)))
  act_mul h k := (congrArg _ (map_mul ..)).trans (Y.actGerm_mul (Y.sec_anti G.le (G.mem_hom D h)) (Y.sec_anti G.le (G.mem_hom D k)))

theorem exists_form (h : s ∈ G.A.hom a c) : ∃ f : Y.Pt → Bop K, ↑f = G.φ s ∧ Off S f ∧ ∀ D, Y.Integral (D + hodge n c - (D + hodge n a)) f ∧
    Y.Acts (D + hodge n a) (D + hodge n c) f ∧ (G.rep D).act a c s = Y.act _ _ f := by
  obtain ⟨f, i, o, e⟩ := G.mem_hom 0 h
  refine ⟨f, e, o, fun D => ?_⟩
  replace i : Y.Integral (D + hodge n c - (D + hodge n a)) f := by simpa using i
  exact ⟨i, ⟨i.mem, o.mono G.le⟩, (congrArg _ e.symm).trans (Y.actGerm_coe ⟨i.mem, o.mono G.le⟩)⟩

theorem rep_one (D a) : (G.rep D).act a a 1 = Y.act _ _ 1 := (congrArg _ G.φ.map_one).trans (Y.actGerm_coe (.one le_rfl))

theorem adic (D) : (G.rep D).IsAdic G.sides where
  integral h := let ⟨_, _, _, k⟩ := G.exists_form h; (k D).2.2 ▸ Y.act_le (k D).1 (k D).2.1.off
  small _ := ⟨_, G.pos, fun a M => by
    obtain ⟨c, o, e, l⟩ := G.scalar
    have o : c.On Y.sitesᶜ := On.mono o (Set.empty_subset _)
    rw [G.rep_one]; dsimp only
    rw [e, Y.actGerm_coe (.const o), Y.act_const _ o, act_comp]; exact l ..⟩

abbrev frames (D : Divisor n) : Piece K G.sides := .mk (V := fun a => Y.frame (D + hodge n a)) (G.adic D) <| Rep.stable_iff.2
  ⟨fun _ _ _ h => let ⟨_, _, _, k⟩ := G.exists_form h; (k D).2.2 ▸ (k D).2.1.image_le _, fun a => Lin.Map.image_le_iff.2 fun x _ => by
    rw [G.rep_one]; simpa [sub_eq_zero] using congr($((Frames.Acts.one (Y := Y.toFrames) (le_refl (D + hodge n a))).one_comp) x)⟩

variable (b : Y.Arrow S)

theorem commutes (X) : (G.rep b.source).Commutes (G.rep b.target) b.map X := fun a c s x h _ => by
  obtain ⟨f, -, o, k⟩ := G.exists_form h
  rw [(k _).2.2, (k _).2.2, ← Lin.Map.comp_apply, ← (b.acts c).act_mul (k _).2.1, ← (o.commute b.on).eq, (k _).2.1.act_mul (b.acts a)]; rfl

abbrev hom : (G.frames b.source).Hom (G.frames b.target) := ⟨b.map, G.commutes b _, fun a => (b.acts a).image_le _⟩

abbrev image : Piece K G.sides := (G.hom b).image

end Gauge
end SteinbergForms.Filling
