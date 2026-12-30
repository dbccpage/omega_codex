import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Constants.CommutingSections
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Matrices.MatrixPencils
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.MeanGenerators

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Lift

open CategoryTheory Limits GaussianFoundations GaussianFoundations.Laurent Matrix GenericFibreTheory.Rational
open QuaternionForms (Mx.img Mx.rk Mx.lin Mx.img_le_img)
open GaussianFoundations.TestsBoundedBy (even odd spare halves even_or_odd)
open Grand.Variety (ev od)
open Grand.Limit (Divisors)
open Grand.Lift (Carrier)
open FormsAsCovers.Summit.Diagonal.PartialClassEmbedding (ground ground_mem)
open FormsAsCovers.Summit.Model.Over (oddCopy_mem)

attribute [local instance] Abelian.hasFiniteBiproducts

local notation "𝔊" => Laurent.Sym

section

variable {K α β : Type} [OpField K] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {I : α → Type} {J : β → Type} [∀ i, Fintype (I i)] [∀ j, Fintype (J j)]

theorem tiles_dvd {x : ∀ i j, Matrix (J j) (I i) K} {Z : ∀ i, Matrix (I i) (I i) K} {Z' : ∀ j, Matrix (J j) (J j) K} (h : ∀ i j, Mx.img (x i j * Z i) ≤ Mx.img (Z' j)) :
    Mx.img (tiles x * blockDiagonal' Z) ≤ Mx.img (blockDiagonal' Z') := by
  choose c e using fun i j => Mx.img_le_img.1 (h i j)
  refine Mx.img_le_img.2 ⟨tiles c, Matrix.ext fun ⟨j, a⟩ ⟨i, b⟩ => ?_⟩
  rw [mul_apply, mul_apply, Fintype.sum_sigma, Fintype.sum_sigma, Fintype.sum_eq_single i fun _ n => by simp [blockDiagonal'_apply_ne _ _ _ n],
    Fintype.sum_eq_single j fun _ n => by simp [blockDiagonal'_apply_ne _ _ _ n.symm]]
  simpa [mul_apply] using congrFun₂ (e i j) a b

theorem scalar_dvd {u : K} {Z : ∀ i, Matrix (I i) (I i) K} (h : ∀ i, Mx.img (u • Z i) ≤ Mx.img (Z i)) : Mx.img (u • blockDiagonal' Z) ≤ Mx.img (blockDiagonal' Z) := by
  choose c e using fun i => Mx.img_le_img.1 (h i)
  exact Mx.img_le_img.2 ⟨blockDiagonal' c, by rw [← blockDiagonal'_mul, ← blockDiagonal'_smul]; exact congrArg _ (funext e)⟩

theorem exists_quasi {x : Matrix α β K} (o : ∀ i j, Lies (.range odd) (x i j)) : ∃ y : Matrix β α K, (∀ i j, Lies (.range odd) (y i j)) ∧ x * y * x = x := by
  obtain ⟨y, e, -⟩ := QuaternionForms.Mx.regular x
  obtain ⟨S, sub, few, l⟩ := (lies_pi.2 fun i => lies_pi.2 (o i)).exists_countable
  obtain ⟨g, fix, k⟩ := exists_within (fun i j => y i j) few sub <| by
    obtain ⟨U, -, -, i⟩ := exists_room (few.preimage odd.injective)
    exact (i.image odd.injective.injOn).mono (by rintro _ ⟨s, m, rfl⟩; exact ⟨⟨s, rfl⟩, m.2⟩)
  have same : x.map (MulSemiringAction.toRingHom 𝔊 K g) = x := l.fixed fix
  exact ⟨y.map (MulSemiringAction.toRingHom 𝔊 K g), fun i => (k.apply i).apply, by simpa only [Matrix.map_mul, same] using congrArg (Matrix.map · (MulSemiringAction.toRingHom 𝔊 K g)) e⟩

theorem exists_preimage {Z : Matrix α α K} {x : Matrix α β K} (z : ∀ i j, Lies (.range odd) (Z i j)) (o : ∀ i j, Lies (.range odd) (x i j)) :
    ∃ p : Matrix β β K, (∀ i j, Lies (.range odd) (p i j)) ∧ Mx.img p = (Mx.img Z).comap (Mx.lin x) := by
  have rest {α : Type} [DecidableEq α] {x : Matrix α α K} (o : ∀ i j, Lies (.range odd) (x i j)) (i j) : Lies (.range odd) ((1 - x) i j) :=
    (o i j).of fun g e => by rw [Matrix.sub_apply, smul_sub, e, one_apply]; split <;> simp
  obtain ⟨g, l, a⟩ := exists_quasi z
  have k := Near.Copy.Rows.lies_mul' (rest (Near.Copy.Rows.lies_mul' z l)) o
  obtain ⟨f, l, b⟩ := exists_quasi k
  refine ⟨_, rest (Near.Copy.Rows.lies_mul' l k), le_antisymm (Submodule.map_le_iff_le_comap.1 ?_) fun v ⟨w, (e : Z *ᵥ w = x *ᵥ v)⟩ => ⟨v, ?_⟩⟩
  · have e : (1 - Z * g) * x * (1 - f * ((1 - Z * g) * x)) = 0 := by rw [Matrix.mul_sub, ← Matrix.mul_assoc, b, Matrix.mul_one, sub_self]
    rw [Matrix.mul_assoc, Matrix.sub_mul, sub_eq_zero, Matrix.one_mul, Matrix.mul_assoc Z] at e
    exact (QuaternionForms.Mx.img_mul ..).ge.trans (Mx.img_le_img.2 ⟨_, e⟩)
  change (1 - f * ((1 - Z * g) * x)) *ᵥ v = v
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← e, mulVec_mulVec w, sub_mul, a]; simp

def turn (u : Kˣ) : K →+* K := .mk' ⟨⟨(u⁻¹.1 * · * u), by simp⟩, by simp [mul_assoc]⟩ (by simp [mul_add, add_mul])

theorem turn_eq {u : Kˣ} {x y : K} : turn u x = y ↔ x * u = u * y := (Eq.congr_left (mul_assoc ..)).trans (Units.inv_mul_eq_iff_eq_mul _)

theorem exists_moved (C : Summit.Near.Copy K) {J J' : Site ↪ Site} (a : ∀ t, J (even t) = even t) (b : ∀ t, J' (even t) = even t) :
    ∃ const lies, (⟨C.L, C.j, (QuaternionForms.moveHom J').comp (C.T.comp (QuaternionForms.moveHom J)), const, lies⟩ : Summit.Near.Copy K).L = C.L := by
  have keep {K : Type} [OpField K] {J : Site ↪ Site} (a : ∀ t, J (even t) = even t) (c : K) : QuaternionForms.moveHom J (ev c) = ev c :=
    QuaternionForms.move_eq_self _ (Grand.Variety.lies_ev c) (Set.forall_mem_range.2 a)
  have lies {K : Type} [OpField K] {J : Site ↪ Site} (a : ∀ t, J (even t) = even t) {S} {x : K} (l : Lies (.range odd ∪ S) x) : Lies (.range odd ∪ S) (QuaternionForms.move J x) :=
    (QuaternionForms.lies_move J l).mono <| by
      rintro _ ⟨t, m, rfl⟩
      obtain ⟨s, e⟩ | e := even_or_odd (J t); swap; exact .inl e
      rwa [← e, J.injective ((a s).trans e)]
  exact ⟨fun c => by simp only [RingHom.comp_apply, keep a, C.const, keep b], fun l => lies b (C.lies (lies a l)), rfl⟩

end

variable {B : Ground} {P L : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {z W h : Deg H} [OpField L]
  (R : Inner Y H A) (split : B.SplitsAt tripleUltrafilter) (k : Fits X z W h) (T : Halves (X.self.all.deg H)) (τ : Probe (X.self.all.axes H) (X.self.all.rich H))

abbrev groundCone (c : B.Cell tripleUltrafilter) (m : ℕ) : Weak.Cone (Op (c.Λ m).L) X.self R.n where
  act a b s := R.on c m a b fun _ => ground Y s
  add p q u v := by rw [map_add]; exact R.on_add split c m ⟨p, q, fun _ => ground_mem Y u⟩ ⟨p, q, fun _ => ground_mem Y v⟩
  mul p q r u v := by rw [_root_.map_mul]; exact R.on_mul split c m ⟨p, q, fun _ => ground_mem Y u⟩ ⟨q, r, fun _ => ground_mem Y v⟩

def Halves.IsTrue : Prop := ∀ ⦃g : Deg H⦄ ⦃s⦄, s ∈ X.self.all.sec g →
  T.od (X.self.all.of g s) = X.self.all.of g (X.self.oddCopy s) ∧ T.ev (X.self.all.of g s) = X.self.all.of g fun l => Grand.Variety.ev (s l)

structure IsShift (R' : Inner Y H A) (a b : Deg H) (x : ∀ g, Matrix (Fin (R'.n (g + b))) (Fin (R.n (g + a))) (Op A.L)) : Prop where
  isLocal {g : Deg H} (i j) : Grand.Limit.IsConvex (g + a).1 → Grand.Limit.IsConvex (g + b).1 → B.IsLocal (A.ι (x g i j))
  comm (c : B.Cell tripleUltrafilter) (m : ℕ) {g g' : Deg H} {t : ℕ × ℕ × ℕ → Y.Ring} : Joins (g + a) (g' + a) t → Joins (g + b) (g' + b) t →
    (c.mat m (x g')).map (oddSiteHom ∅) * (R.on c m (g + a) (g' + a) t).map (oddSiteHom B.rowsᶜ) = (R'.on c m (g + b) (g' + b) t).map (oddSiteHom B.rowsᶜ) * (c.mat m (x g)).map (oddSiteHom ∅)

include split in
theorem isShift_act {a b : Deg H} {s : _ → Y.Ring} (mem : ∀ q, s q ∈ Y.all.sec ↑(b - a)) : IsShift R R a b fun g => R.act (g + a) (g + b) s :=
  have j {g : Deg H} (l u) : Joins (g + a) (g + b) s := ⟨l, u, by rwa [add_sub_add_left_eq_sub]⟩
  ⟨fun _ _ l u => R.isLocal (j l u) _ _, fun c m _ _ _ u v => on_comm R c m split u v (j u.1 v.1) (j u.2 v.2)⟩

def Among {G B α β : Type} (Ω : Set G) (S : Set B) (a : α → G) (b : β → G) (s : α → β → B) : Prop := (∀ i, a i ∈ Ω) ∧ (∀ j, b j ∈ Ω) ∧ ∀ i j, s i j ∈ S

structure Term (c : B.Cell tripleUltrafilter) (m : ℕ) (f : Op (c.Λ m).L →+* L) (size : RamanujanBound.Ops (Far.Lift.Sym (X.self.all.rich H)) (Spaces (Op (c.Λ m).L)ᵐᵒᵖ) → ℝ) where
  Z (a : Deg H) : Matrix (k.TwoRowIndex R.n a) (k.TwoRowIndex R.n a) L
  natural {a b : Deg H} {x} : Grand.Limit.IsConvex a.1 → Grand.Limit.IsConvex b.1 → IsShift R R a b x → Mx.img ((k.win fun g => c.mat m (x g)).map f * Z a) ≤ Mx.img (Z b)
  rows : Set (Deg H)
  secs : Set X.self.Ring
  rank (o : Opens z (groundCone R split c m)) {V : Type} [Ring V] [RamanujanBound.BigLength V] {Λ : _ ⥤ Spaces V} {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] {a : α → Deg H} {b : β → Deg H}
    {s : α → β → X.self.Ring} (l : Far.Lift.Lifts Λ size) (p : ∀ i, Grand.Limit.IsConvex (a i).1) (q : ∀ j, Grand.Limit.IsConvex (b j).1) (n : ∀ i j, s i j ∈ X.self.all.sec ↑(b j - a i)) :
    Among rows secs a b s →
    Mx.rk (fromCols ((tiles fun i j => k.win fun g => R.on c m (g + a i) (g + b j) fun _ => ground Y (s i j)).map f) (blockDiagonal' (Z <| b ·))) = Mx.rk (blockDiagonal' (Z <| b ·)) +
      RamanujanBound.rank (biproduct.matrix fun i j => (onOps _ (blur _) ⋙ Λ).map (k.even o R.hide (p i) (q j) (n i j)))

variable {T}

variable {R split} {c : B.Cell tripleUltrafilter} {m : ℕ} {f : Op (c.Λ m).L →+* L} (o : Opens z (groundCone R split c m))

def Kernels.row {size} (N : Kernels size f) (a : Deg H) := N.Z fun s => (k.symbols o a s).map R.hide

end FormsAsCovers.Summit.Prime.Lift
