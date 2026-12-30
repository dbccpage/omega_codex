import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Product.Tensor
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Limit
import Gln.GaussianModel.RationalPoints.Scalars.Tensor

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Filter Topology Product
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {U U₁ U₂ I ι κ : Type} [Finite ι] [Finite κ]
  [AddCommGroup U] [Module ℝ U] [ShiftRightModule c.spectrum U] [AddCommGroup U₁] [Module ℝ U₁] [ShiftRightModule c.spectrum U₁]
  [AddCommGroup U₂] [Module ℝ U₂] [ShiftRightModule c.spectrum U₂] {S : Set Site} {f₁ : ShiftEquivariantMap U U₁} {f₂ : ShiftEquivariantMap U U₂}
  {k : Type} [Field k] [Module k L.M] [Scalars k L] [c.spectrum.Growth]

theorem Product.rk_corner {α : Type*} [Lattice α] [OrderBot α] [RankLattice α] [IsModularLattice α] {a' a b' b n : α} (h : a' ≤ a) (k : b' ≤ b)
    (l : a' ⊓ b ⊔ a ⊓ b' ≤ n) (u : n ≤ a' ⊔ b') : rk (a ⊓ b ⊔ n) - rk n = rk (a ⊓ b) - rk (a' ⊓ b) - rk (a ⊓ b') + rk (a' ⊓ b') := by
  have h₁ := rk_sup_add_inf (a ⊓ b) n
  have h₂ := rk_sup_add_inf (a' ⊓ b) (a ⊓ b')
  rw [corner_between h k l u] at h₁
  rw [show a' ⊓ b ⊓ (a ⊓ b') = a' ⊓ b' by order] at h₂
  linarith

theorem Product.left_pow {L : Lin} (Q : L.Sub Unit) : (Q.pow ι).left κ = Q.pow _ := by ext; simpa using forall_comm
theorem Product.right_pow {L : Lin} (Q : L.Sub Unit) : (Q.pow ι).right κ = Q.pow _ := by ext; simp

namespace Piece
variable {P : Piece c U} {P₁ : Piece c U₁} {P₂ : Piece c U₂} {X X' : L.Sub ι} {Y : L.Sub κ}

theorem Lies.mono {T} (h : P.Lies S) (l : S ⊆ T) : P.Lies T := ⟨h.1.trans l, On.mono h.2 l, On.mono h.3 l⟩

theorem has_left (h : P.Has X) : P.Has (X.left κ) := ⟨Class.left _ h.1, (left_pow _).ge.trans (left_mono h.2), (left_mono h.3).trans (left_pow _).le⟩
theorem has_right (h : P.Has X) : P.Has (X.right κ) := .pi fun _ => h

namespace IsProd
variable (p : P.IsProd P₁ P₂ f₁ f₂)
include p

theorem symm : P.IsProd P₂ P₁ f₂ f₁ := ⟨p.right, p.left, p.axes.trans (Finset.union_comm ..), p.disjoint.symm, fun x => (p.probe x).trans (add_comm ..),
  fun x => (p.form x).trans (add_comm ..), le_trans (by order) p.le_lo, p.lo_le.trans (sup_comm ..).le, by rw [p.hi, inf_comm]⟩

theorem top_eq : (P.top : L.Sub ι) = P₁.top ⊓ P₂.top ⊔ P.bot := by simp only [top, p.hi, pow_sup, pow_inf]
theorem bot_le : (P.bot : L.Sub ι) ≤ P₁.bot ⊔ P₂.bot := (pow_mono p.lo_le).trans (by rw [pow_sup])

theorem le_bot (x : X ≤ P₁.top) (y : X' ≤ P₂.top) : P₁.bot ⊓ X' ⊔ X ⊓ P₂.bot ≤ P.bot :=
  le_trans (by rw [pow_sup, pow_inf, pow_inf]; gcongr) (pow_mono p.le_lo)

theorem sup_inf (x : P₁.Has X) : (X ⊔ P₂.bot) ⊓ P.top = X ⊓ P₂.top ⊔ P.bot := by
  have := p.le_bot (ι := ι) le_rfl le_rfl
  rw [p.top_eq, inf_comm, sup_comm _ P.bot, sup_inf_assoc_of_le _ (p.bot_le.trans (sup_le_sup_right x.2 _)), corner x.3 P₂.bot_le_top]
  order

theorem induced_eq (x : P₁.Has X) : X ⊓ P.top ⊔ P.bot = X ⊓ P₂.top ⊔ P.bot := by
  have := p.sup_inf x; have := p.top_eq (ι := ι); have := x.3
  exact le_antisymm (sup_le (le_trans (inf_le_inf_right _ le_sup_left) (p.sup_inf x).le) le_sup_right) (by order)

theorem induced_inf (x : P₁.Has X) (y : P₂.Has X') : (X ⊓ P.top ⊔ P.bot) ⊓ (X' ⊓ P.top ⊔ P.bot) = X ⊓ X' ⊔ P.bot := by
  have b := p.le_bot (ι := ι) le_rfl le_rfl
  have c := corner x.2 y.3
  have e := (p.symm.sup_inf y).ge.trans inf_le_left
  rw [p.induced_eq x, p.symm.induced_eq y, sup_comm (X ⊓ P₂.top), sup_inf_assoc_of_le _ le_sup_right]
  have := x.3; have := y.3
  refine le_antisymm (sup_le le_sup_right ((inf_le_inf_left _ (e.trans (sup_comm ..).le)).trans (c.le.trans ?_))) ?_ <;> clear c e <;> order

theorem induced_tens (x : P₁.Has X) (y : P₂.Has Y) : (X ⊓ P.top ⊔ P.bot).tens (Y ⊓ P.top ⊔ P.bot) = X.tens Y ⊔ P.bot := by
  simpa only [tens, left_sup, left_inf, right_sup, right_inf, left_pow, right_pow] using p.induced_inf (has_left (κ := κ) x) (has_right y)

variable (a : P₁.Lies S) (b : P₂.Lies Sᶜ)
include a b

theorem joins (x : U) : Joins P₁.vars P₂.vars P.vars S (P₁.probe (f₁ x)) (P₂.probe (f₂ x)) (P.probe x) := by
  have d := Finset.disjoint_left.1 p.disjoint
  refine ⟨⟨p.left, p.right, p.axes, a.1, b.1⟩, fun F m => ?_, fun F m => ?_⟩
  · simp [p.probe, Vars.keep_apply, m, d m]
  · simp [p.probe, Vars.keep_apply, m, Finset.disjoint_right.1 p.disjoint m]

theorem fin_left (x : P₁.Fin X) (o : On S X) (v : U) : P.vars.Fin (P.probe v) X := (p.joins a b v).fin (x.fin _) x.le_ambient_pow o

theorem rk_induced (x : P₁.Has X) (o : On S X) : P.rk (X ⊓ P.top ⊔ P.bot) = P₁.rk X * P₂.size := by
  have q : On S (P₁.bot : L.Sub ι) := Class.pow _ a.lo
  rw [p.induced_eq x, Piece.rk, rk_corner x.2 P₂.bot_le_top (p.le_bot x.3 le_rfl) p.bot_le, rk_inf_pow (On.indep_compl o b.hi),
    rk_inf_pow (On.indep_compl o b.lo), rk_inf_pow (On.indep_compl q b.hi), rk_inf_pow (On.indep_compl q b.lo), Piece.rk, size]
  ring

theorem rk_tens (x : P₁.Has X) (y : P₂.Has Y) (o : On S X) (o' : On Sᶜ Y) : P.rk (X.tens Y ⊔ P.bot) = P₁.rk X * P₂.rk Y := by
  have q : On S (P₁.bot : L.Sub ι) := Class.pow _ a.lo
  have q' : On Sᶜ (P₂.bot : L.Sub κ) := Class.pow _ b.lo
  have h₁ := Tensor.rk_tens o o'; have h₂ := Tensor.rk_tens o q'; have h₃ := Tensor.rk_tens q o'; have h₄ := Tensor.rk_tens q q'
  simp only [tens, left_pow, right_pow] at h₁ h₂ h₃ h₄
  rw [Piece.rk, tens, rk_corner (has_left x).2 (has_right y).2 (p.le_bot (has_left x).3 (has_right y).3) p.bot_le, h₁, h₂, h₃, h₄, Piece.rk, Piece.rk]
  ring

end IsProd
end Piece

namespace Stages
variable {W : Stages c U I} {W₁ : Stages c U₁ I} {W₂ : Stages c U₂ I} {𝒰 : Ultrafilter I} {K K₁ K₂ : Lin} [Ranked K] [Module k K.M] [Linear k K]
  [Ranked K₁] [Module k K₁.M] [Linear k K₁] [Ranked K₂] [Module k K₂.M] [Linear k K₂] {Λ : W.Limit 𝒰 k K} {Λ₁ : W₁.Limit 𝒰 k K₁} {Λ₂ : W₂.Limit 𝒰 k K₂}

theorem Limit.Factors.apply {π φ} (h : Λ₁.Factors Λ 1 π φ) {X : W₁.Family ι} {Y} (t : Λ₁.To X Y) :
    Λ.To (fun n j => X n (π n j) ⊓ (W n j).top ⊔ (W n j).bot) (φ Y) := by simpa using h t

namespace Prod
variable (p : W.Prod W₁ W₂ f₁ f₂)

@[simps] def symm : W.Prod W₂ W₁ f₂ f₁ := ⟨p.snd, p.fst, fun n => Prod.swap_bijective.comp (p.bijective n), p.disjoint.symm, p.right, p.left,
  fun n j => (p.piece n j).symm, fun n j => (p.weight n j).trans (mul_comm ..)⟩

theorem sum_eq {M : Type*} [AddCommMonoid M] (n) (f : (W₁ n).J → (W₂ n).J → M) : ∑ j, f (p.fst n j) (p.snd n j) = ∑ a, ∑ b, f a b :=
  ((p.bijective n).sum_comp fun j => f j.1 j.2).trans (Fintype.sum_prod_type _)

theorem sum_mul (n) (f : (W₁ n).J → ℝ) (g : (W₂ n).J → ℝ) : (W n).sum (fun j => f (p.fst n j) * g (p.snd n j)) = (W₁ n).sum f * (W₂ n).sum g := by
  simp only [Stage.sum, Finset.sum_mul_sum, ← p.sum_eq n, p.weight, mul_mul_mul_comm]

include p in
theorem lies (n j) : (W₂ n j).Lies W₁.sitesᶜ := (W₂.lies n j).mono p.disjoint.subset_compl_left

variable {X : W₁.Family ι} {Y : W₂.Family κ}

theorem has_left (x : W₁.Has X) : W.Has fun n j => X n (p.fst n j) ⊓ (W n j).top ⊔ (W n j).bot :=
  W.has_induced (fun n j => ((p.piece n j).joins (W₁.lies ..) (p.lies ..) 0).union.sh (x.has ..).sh (x.on ..)) fun _ _ => On.mono (x.on ..) p.left

theorem fin_left (x : W₁.Fin X) : W.Fin fun n j => X n (p.fst n j) ⊓ (W n j).top ⊔ (W n j).bot :=
  W.fin_induced (fun n j => (p.piece n j).fin_left (W₁.lies ..) (p.lies ..) (x.piece ..) (x.on ..)) fun _ _ => On.mono (x.on ..) p.left

theorem rk_left (x : W₁.Has X) (n) : (W n).rk (fun j => X n (p.fst n j) ⊓ (W n j).top ⊔ (W n j).bot) = (W₁ n).rk (X n) * (W₂ n).size :=
  ((W n).sum_congr fun j => (p.piece n j).rk_induced (W₁.lies ..) (p.lies ..) (x.has ..) (x.on ..)).trans
    (p.sum_mul n (fun j => (W₁ n j).rk (X n j)) fun j => (W₂ n j).size)

variable (X Y) in
def tens : W.Family (ι × κ) := fun n j => (X n (p.fst n j)).tens (Y n (p.snd n j)) ⊔ (W n j).bot

theorem fin_tens (x : W₁.Fin X) (y : W₂.Fin Y) : W.Fin (p.tens X Y) := by
  have a := p.fin_left x
  have b := p.symm.fin_left y
  refine .of (fun n j => ?_) fun n j => ?_ <;> rw [tens, ← (p.piece n j).induced_tens (x.has ..) (y.has ..)]
  · exact ⟨(Piece.has_left (a.has n j)).inf (Piece.has_right (b.has n j)), fun v => Class.tens _ (a.fin n j v) (b.fin n j v)⟩
  · exact Class.tens _ (a.on n j) (b.on n j)

variable (Λ Λ₁) in
theorem exists_emb (size : Tendsto (fun n => (W₂ n).size) 𝒰 (𝓝 1)) : ∃ l : Emb K₁ K, l.KeepsScalars k ∧ Λ₁.Factors Λ 1 p.fst l := by
  refine (Λ₁.exists_emb Λ (fun X n j => X n (p.fst n j) ⊓ (W n j).top ⊔ (W n j).bot) p.has_left (fun f _ _ l n j => ?_) (fun x t => ?_)
    fun {_ _ _ _ X Y} f x y n j => ?_).imp fun l h => ⟨h.1, fun _ _ _ _ t => by simpa using h.2 t⟩
  · exact sup_le (le_trans (by rw [scalarComap_inf]; exact inf_le_inf (l ..) (pow_le_scalarComap ..)) (scalarComap_mono f le_sup_left))
      ((pow_le_scalarComap ..).trans (scalarComap_mono f le_sup_right))
  · simpa only [p.rk_left x, mul_one] using t.mul size
  · have z : (W₁ n (p.fst n j)).Has (X n (p.fst n j) ⊓ (Y n (p.fst n j)).scalarComap f) := ((Λ₁.to_lim x).inf_kcomap (Λ₁.to_lim y) f).has.has ..
    have i := On.indep_compl (y.on n (p.fst n j)) (p.lies n (p.snd n j)).lo
    have q := p.piece n j
    rw [q.induced_eq z, q.induced_eq (x.has ..), q.induced_eq (y.has ..), ← q.sup_inf z, ← q.sup_inf (x.has ..), ← q.sup_inf (y.has ..), scalarComap_inf,
      kcomap_sup_pow i, inf_sup_pow (On.indep_compl (x.on ..) (p.lies ..).lo) (Indep.of_apart (Class.kcomap _ i.apart))]
    order

variable {l : Emb K₁ K} {r : Emb K₂ K} (a : Λ₁.Factors Λ 1 p.fst l) (b : Λ₂.Factors Λ 1 p.snd r)
include a b

theorem to_tens {A B} (x : Λ₁.To X A) (y : Λ₂.To Y B) : Λ.To (p.tens X Y) ((l A).tens (r B)) :=
  ((a.apply x).left.inf (b.apply y).right).of_eq fun n j => (p.piece n j).induced_tens (x.has.has ..) (y.has.has ..)

theorem rk_tens (A : K₁.Sub ι) (B : K₂.Sub κ) : rk ((l A).tens (r B)) = rk A * rk B := by
  obtain ⟨X, x⟩ := Λ₁.exists_to A
  obtain ⟨Y, y⟩ := Λ₂.exists_to B
  refine tendsto_nhds_unique (p.to_tens a b x y).tendsto_rk ((x.tendsto_rk.mul y.tendsto_rk).congr fun n => (p.sum_mul n _ _).symm.trans ?_)
  exact (W n).sum_congr fun j => ((p.piece n j).rk_tens (W₁.lies ..) (p.lies ..) (x.has.has ..) (y.has.has ..) (x.has.on ..) (On.compl (y.has.on ..) p.disjoint)).symm

end Prod
end Stages
end GaussianFoundations.Points.Construction.Flat
