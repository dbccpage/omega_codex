import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Matrices.NaturalKernels
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Functor.Basic
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Tests.ConstantIndependence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.RowExtension

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Lift

open CategoryTheory Limits QuaternionForms RamanujanBound Ram RamanujanBound.Axes Matrix GenericFibreTheory.Rational Tests.Filtration
open GaussianFoundations.Laurent (OpField Lies)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Summit.Far.Lift (numbers huge IsSylvester Lifts)
open FormsAsCovers.Summit.Model.Over (oddCopy_mem)

attribute [local instance] Abelian.hasFiniteBiproducts

variable {P K L ι γ δ α β : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} [OpField K] [OpField L] [Fintype ι] [Fintype γ] [Fintype δ]
  [Fintype α] [Fintype β] {n : Deg H → ℕ} {z W h a b g g' : Deg H} {s : X.self.Ring}

theorem rank_matrix_le {C : Type*} [Category C] [Abelian C] [SemiLength C] {A A' : α → C} {B B' : β → C} {f : ∀ i j, A i ⟶ B j} {g : ∀ i j, A' i ⟶ B' j} (u : ∀ i, A' i ⟶ A i)
    (v : ∀ j, B j ⟶ B' j) (e : ∀ i j, u i ≫ f i j ≫ v j = g i j) : RamanujanBound.rank (biproduct.matrix g) ≤ RamanujanBound.rank (biproduct.matrix f) := by
  refine (congrArg _ (biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => ?_)).trans_le (rank_comp_comp_le (biproduct.map u) (biproduct.matrix f) (biproduct.map v))
  simp [e]

theorem act_component {G B S : Type} {C : Type*} [Category C] [Preadditive C] [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
    (M : GrMod 𝒜 C) (a b x) : M.act a b x = M.act a b (DirectSum.decompose 𝒜 x (b - a)) := by
  refine DirectSum.Decomposition.inductionOn 𝒜 (by simp) (fun {g} x => ?_) (fun _ _ p q => by simp [p, q]) x
  obtain rfl | ne := eq_or_ne g (b - a); simp
  rw [DirectSum.decompose_of_mem_ne 𝒜 x.2 ne, map_zero]; exact M.act_of_ne x.2 fun e => ne (by simp [← e])

variable (K ι) in
abbrev tuples : Spaces Kᵐᵒᵖ := (blur _).obj ⟨.of _ (ι → K), tuples_fin.lt_top⟩

def onTuples (x : Matrix γ ι K) : tuples K ι ⟶ tuples K γ := (blur _).map (ObjectProperty.homMk (ModuleCat.ofHom (Mx.lin x)))

@[reassoc] theorem onTuples_mul (x : Matrix γ ι K) (y : Matrix δ γ K) : onTuples x ≫ onTuples y = onTuples (y * x) := by
  rw [onTuples, onTuples, onTuples, ← Functor.map_comp, Mx.lin_mul]; rfl

theorem onTuples_add (x y : Matrix γ ι K) : onTuples x + onTuples y = onTuples (x + y) :=
  (blur _).map_add.symm.trans ((blur _).congr_map (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun v => (add_mulVec x y v).symm))))

theorem onTuples_zero : onTuples (0 : Matrix γ ι K) = 0 := by simpa using onTuples_add (0 : Matrix γ ι K) 0

theorem onTuples_one [DecidableEq ι] : onTuples (1 : Matrix ι ι K) = 𝟙 _ := by rw [onTuples, Mx.lin_one]; exact (blur _).map_id _

variable (Γ : Weak.Cone K X.self n)

variable (z) in
def Opens : Prop := 0 ≤ z.1 ∧ ∀ a b : Deg H, ∃ N : Matrix (Fin (n a)) (Fin (n b)) K, IsConvex a.1 → b - a = z → N * Γ.act a b 1 = Γ.act a a 1 ∧ Γ.act a b 1 * N = Γ.act b b 1

def letter (g : Deg H) (x : X.self.all.Alg H) : X.self.Ring := X.self.all.value (DirectSum.decompose (X.self.all.deg H) x g).1

theorem letter_mem (g : Deg H) (x) : letter (X := X) g x ∈ X.self.all.sec g := value_mem (SetLike.coe_mem _)

theorem mem_moved (m : s ∈ X.self.all.sec ↑(g' - g)) (a) : s ∈ X.self.all.sec ↑(g' + a - (g + a)) := by rwa [add_sub_add_right_eq_sub]

namespace Fits

variable (k : Fits X z W h)

local notation "lo" => low (Fits.support k)
local notation "hi" => high (Fits.support k)

theorem rows : IsConvex (lo).1 ∧ IsConvex (hi).1 ∧ IsConvex (lo - z).1 := by
  have c : h ∈ (X.self.all.rich H).nef := k.ample.nef
  refine ⟨nsmul_mem c _, nsmul_mem c _, ?_⟩
  have := (k.small.of_le c (inv_le_one_of_one_le₀ (by linarith [Far.Lift.le_huge (r := d) (n := 0)]))).2
  exact show (d + 1) • h - z ∈ (X.self.all.rich H).nef by rw [succ_nsmul, add_sub_assoc]; exact add_mem (nsmul_mem c _) (one_smul ℝ h ▸ this)

variable (n) in
abbrev TwoRowIndex (a : Deg H) := Fin (n (lo + a)) ⊕ Fin (n (hi + a))

def win {n' : Deg H → ℕ} (x : ∀ g, Matrix (Fin (n' (g + b))) (Fin (n (g + a))) K) : Matrix (k.TwoRowIndex n' b) (k.TwoRowIndex n a) K := fromBlocks (x _) 0 0 (x _)

theorem window_map₄ {n' : Deg H → ℕ} (x : ∀ g, Matrix (Fin (n' (g + b))) (Fin (n (g + a))) K) (f : K →+* L) : (k.win x).map f = k.win fun g => (x g).map f := by simp [win, fromBlocks_map]

variable {Γ} (o : Opens z Γ)

open Classical in
def symbols (a : Deg H) : Far.Lift.Sym (X.self.all.rich H) → Matrix (k.TwoRowIndex n a) (k.TwoRowIndex n a) K
  | .row => fromBlocks 0 0 0 (Γ.act _ _ 1)
  | .sec x => fromBlocks 0 0 (Γ.act _ _ (X.self.oddCopy (letter (hi - lo) x))) 0
  | .frac f => if f.1 ∈ k.support.charts then
    fromBlocks (Γ.act (lo - z + a) (lo + a) (X.self.oddCopy (letter (lo - (lo - z)) (f.1.s f.2).x)) * ((o.2 (lo - z + a) (lo + a)).choose * Γ.act (lo + a) (lo + a) 1)) 0 0 0 else 0

def three : Set (Deg H) := {lo - z, lo, hi}

def letters (y : Far.Lift.Sym (X.self.all.rich H)) : Set X.self.Ring :=
  {1, match y with | .row => 1 | .sec x => letter (hi - lo) x | .frac f => letter (lo - (lo - z)) (f.1.s f.2).x}

theorem win_mul_symbols_comm_of_oddCopy {n'} {Γ' : Weak.Cone K X.self n'} (o' : Opens z Γ') (p : IsConvex a.1) (q : IsConvex b.1) (f f' : K →+* K) (x : ∀ g, Matrix (Fin (n' (g + b))) (Fin (n (g + a))) K) (s)
    (e : ∀ ⦃g g' : Deg H⦄ ⦃t⦄, g ∈ k.three → g' ∈ k.three → t ∈ k.letters s → IsConvex g.1 → IsConvex g'.1 → t ∈ X.self.all.sec ↑(g' - g) →
      x g' * (Γ.act (g + a) _ (X.self.oddCopy t)).map f = (Γ'.act (g + b) _ (X.self.oddCopy t)).map f' * x g) :
    k.win x * (k.symbols o a s).map f = (k.symbols o' b s).map f' * k.win x := by
  obtain ⟨l, u, c⟩ := k.rows
  obtain ⟨bot, mid, top⟩ : lo - z ∈ k.three ∧ lo ∈ k.three ∧ hi ∈ k.three := by simp [three]
  have one {g g' : Deg H} (l : IsConvex g.1) (u : IsConvex g'.1) (m) (x : g ∈ k.three) (y : g' ∈ k.three) := e (t := 1) x y (Set.mem_insert ..) l u m
  simp only [map_one] at one
  obtain _ | y | y := s
  · simpa [win, symbols, fromBlocks_map, fromBlocks_multiply] using one u u (X.self.all.one_mem_sub _) top top
  · simpa [win, symbols, fromBlocks_map, fromBlocks_multiply] using e mid top (.inr rfl) l u (letter_mem _ y)
  rw [symbols, symbols]; split; swap; simp
  have m : (1 : X.self.Ring) ∈ X.self.all.sec ↑(lo - (lo - z)) := by rw [sub_sub_cancel]; exact X.self.sec_le o.1 (by simpa using X.self.const_mem_sec 1)
  have mem := oddCopy_mem (letter_mem (X := X) (lo - (lo - z)) (y.1.s y.2).x)
  have key {A B A' B' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] {x : Matrix A' A K} {x₀ : Matrix B' B K} {S U : Matrix A B K} {S' U' : Matrix A' B' K} {N : Matrix B A K} {E}
      {F E' : Matrix A' A' K} (s : x * S.map f = S'.map f' * x₀) (u : x * U.map f = U'.map f' * x₀) (e : x * Matrix.map E f = E'.map f' * x) (a : F * U' = S') (b : U * N = E) (c : F * E' = F) :
      x * (S * N).map f = F.map f' * x := by
    rw [Matrix.map_mul, ← Matrix.mul_assoc, s, ← a, Matrix.map_mul, Matrix.mul_assoc (F.map f'), ← u, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.map_mul, b, e, ← Matrix.mul_assoc, ← Matrix.map_mul, c]
  have sq {n} (Γ : Weak.Cone K X.self (H := H) n) {g : Deg H} (p : IsConvex g.1) := (Γ.mul p p p (X.self.all.one_mem_sub g) (X.self.all.one_mem_sub g)).trans (congrArg _ (one_mul 1))
  have c' : IsConvex (lo - z + b).1 := c.add q
  have l' : IsConvex (lo + b).1 := l.add q
  simp only [win, fromBlocks_map, fromBlocks_multiply, Matrix.map_zero _ f.map_zero, Matrix.map_zero _ f'.map_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  refine congrArg (fromBlocks · _ _ _) (key (e bot mid (.inr rfl) c l (letter_mem ..)) (one c l m bot mid) (one l l (X.self.all.one_mem_sub _) mid mid)
    ?_ ?_ (by rw [Matrix.mul_assoc, Matrix.mul_assoc, sq Γ' l']))
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, Γ'.mul c' l' l' (mem_moved m b) (X.self.all.one_mem_sub _), one_mul, ((o'.2 ..).choose_spec c' (by abel)).1,
      Γ'.mul c' c' l' (X.self.all.one_mem_sub _) (mem_moved mem b), mul_one]
  rw [← Matrix.mul_assoc, ((o.2 (lo - z + a) _).choose_spec (c.add p) (by abel)).2, sq Γ (g := lo + a) (l.add p)]

theorem win_mul_symbols_comm {n'} {Γ' : Weak.Cone K X.self n'} (o' : Opens z Γ') (p : IsConvex a.1) (q : IsConvex b.1) (f f' : K →+* K) (x : ∀ g, Matrix (Fin (n' (g + b))) (Fin (n (g + a))) K)
    (e : ∀ ⦃g g' : Deg H⦄ ⦃s⦄, IsConvex g.1 → IsConvex g'.1 → s ∈ X.self.all.sec ↑(g' - g) →
      x g' * (Γ.act (g + a) _ (X.self.oddCopy s)).map f = (Γ'.act (g + b) _ (X.self.oddCopy s)).map f' * x g) (s) :
    k.win x * (k.symbols o a s).map f = (k.symbols o' b s).map f' * k.win x := k.win_mul_symbols_comm_of_oddCopy o o' p q f f' x s fun _ _ _ _ _ _ l u m => e l u m

theorem _root_.FormsAsCovers.Summit.Prime.Lift.even_mem {u} (m : s ∈ X.self.all.sec u) : (fun l => Grand.Variety.ev (s l)) ∈ X.self.all.sec u :=
  let ⟨g, e⟩ := QuaternionForms.exists_move_eq GaussianFoundations.TestsBoundedBy.even s
  Set.mem_of_eq_of_mem ((funext fun l => (QuaternionForms.map_move GaussianFoundations.TestsBoundedBy.even (fun s : X.self.Ring => s l) (fun _ _ => rfl) _).symm).trans e) (X.self.hasSwaps.copy g m)

variable (f : K →+* K)

def even (p : IsConvex a.1) (q : IsConvex b.1) (m : s ∈ X.self.all.sec ↑(b - a)) : (matrices fun s => (k.symbols o a s).map f) ⟶ matrices fun s => (k.symbols o b s).map f :=
  have mem (g) := even_mem (u := ↑(g + b - (g + a))) (s := s) (by rwa [add_sub_add_left_eq_sub])
  Mod.hom _ _ (Mx.lin (k.win fun g => (Γ.act (g + a) (g + b) fun l => Grand.Variety.ev (s l)).map f)) fun y v =>
    (mulVec_mulVec ..).trans (.trans (congrArg (· *ᵥ v) (k.win_mul_symbols_comm o o p q f f _ (fun g g' t l u n => by
      rw [← Matrix.map_mul, ← Matrix.map_mul, Γ.mul (a := g + a) (b := g' + a) (c := g' + b) (l.add p) (u.add p) (u.add q) (mem_moved (oddCopy_mem n) _) (mem _),
        Γ.mul (a := g + a) (b := g + b) (c := g' + b) (l.add p) (l.add q) (u.add q) (mem _) (mem_moved (oddCopy_mem n) _)]
      exact congrArg (fun s => (Γ.act _ _ s).map f) (funext fun l => (Grand.Variety.evenEmbedding_apart_oddEmbedding ..).commute)) y)) (mulVec_mulVec ..).symm)

set_option maxHeartbeats 400000 in
theorem rank_even_sections [DecidableEq β] {V : Type*} [Category V] [Abelian V] [SemiLength V] {Λ : Ops (Far.Lift.Sym (X.self.all.rich H)) (Spaces Kᵐᵒᵖ) ⥤ V} {c} (syl : IsSylvester c) (l : Lifts Λ c)
    {τ : K →+* L} (Z : Kernels (fun X => c ((onOps _ (blur _)).obj X)) τ) {a : α → Deg H} {b : β → Deg H} (p : ∀ i, IsConvex (a i).1) (q : ∀ j, IsConvex (b j).1) {s : α → β → X.self.Ring}
    (m : ∀ i j, s i j ∈ X.self.all.sec ↑(b j - a i)) : letI 𝒦 := blockDiagonal' fun j => Z.Z fun s => (k.symbols o (b j) s).map f
    Mx.rk (fromCols ((tiles fun i j => k.win fun g => (Γ.act (g + a i) (g + b j) fun l => Grand.Variety.ev (s i j l)).map f).map (τ.comp Grand.Variety.od)) 𝒦) =
      Mx.rk 𝒦 + RamanujanBound.rank (biproduct.matrix fun i j => (onOps _ (blur _) ⋙ Λ).map (k.even o f (p i) (q j) (m i j))) :=
  have same := Z.img_sum fun j s => (k.symbols o (b j) s).map f
  (rk_cols rfl same.symm).trans ((Z.rank_matrix _ (syl.comap (onOps _ (blur _))) (syl.lifts_comp l _) (fun i j => k.even o f (p i) (q j) (m i j)) _ fun _ _ => rfl).trans
    (congrArg (Rk.real · ⊥ + _) same))

end Fits

end FormsAsCovers.Summit.Prime.Lift
