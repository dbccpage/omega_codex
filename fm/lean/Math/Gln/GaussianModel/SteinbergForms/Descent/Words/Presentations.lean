import Gln.GaussianModel.SteinbergForms.Descent.Words.RegularModules
import Gln.GaussianModel.SteinbergForms.Descent.WildLangton
import Gln.GaussianModel.MaassForms.RichFields.Complement

noncomputable section

namespace SteinbergForms.ModuleWords
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Finset Maass Descent
variable {Ω L : Lin} [Tensor Ω] {Λ Λ' J : Type} [Fintype Λ] [Fintype Λ'] [Fintype J] [Preorder J]
set_option linter.unusedSectionVars false

variable (Ω) in
abbrev Pair := Ω.Sub Unit × Ω.Sub Unit

def Obj.pair (X : Obj Ω) : Pair Ω := (X.top, X.rel)

namespace Pair
variable {A B C D : Pair Ω} {S T : Set Site} {K : Class Ω}

def mul (A B : Pair Ω) : Pair Ω := (A.1 ⊓ B.1, A.2 ⊓ B.1 ⊔ A.1 ⊓ B.2)
def dim (A : Pair Ω) : ℝ := exc A.1 A.2
def In (A : Pair Ω) (K : Class Ω) : Prop := K A.1 ∧ K A.2

structure Apart (A B : Pair Ω) : Prop where
  top : Indep A.1 B.1
  left : Indep A.2 B.1
  right : Indep A.1 B.2

theorem mul_comm (A B : Pair Ω) : A.mul B = B.mul A := by simp only [mul, inf_comm, sup_comm]
theorem In.mul (a : A.In K) (b : B.In K) : (A.mul B).In K := ⟨K.inf a.1 b.1, K.sup (K.inf a.2 b.1) (K.inf a.1 b.2)⟩
theorem In.on (a : A.In (On S)) (l : S ⊆ T) : A.In (On T) := ⟨On.mono a.1 l, On.mono a.2 l⟩
theorem In.apart (a : A.In (On Sᶜ)) (b : B.In (On S)) : Apart A B := by constructor <;> sites [a.1, a.2, b.1, b.2]
theorem Apart.symm (h : Apart A B) : Apart B A := ⟨h.1.symm, h.3.symm, h.2.symm⟩

theorem Apart.mul (h : Apart A C) (k : Apart B C) : Apart (A.mul B) C :=
  ⟨h.1.inf_left k.1, (h.2.inf_left k.1).sup_left (h.1.inf_left k.2), h.3.inf_left k.3⟩

theorem mul_right_comm (a : Apart A B) (b : Apart A C) (c : Apart B C) : (A.mul B).mul C = (A.mul C).mul B := by
  simp only [mul, (b.2.inf_left c.1).sup_inf (b.1.inf_left c.2), (a.2.inf_left c.1.symm).sup_inf (a.1.inf_left c.3.symm)]; ext : 1 <;> dsimp only <;> ac_rfl

theorem mul_assoc (a : Apart A B) (b : Apart A C) (c : Apart B C) : (A.mul B).mul C = A.mul (B.mul C) := by
  rw [mul_comm A, mul_right_comm a.symm c b, mul_comm]

theorem sup_eq (s : Finset Λ) (P : Λ → Pair Ω) : s.sup P = (s.sup fun a => (P a).1, s.sup fun a => (P a).2) := by
  classical induction s using Finset.induction_on <;> simp [*, Prod.ext_iff]

theorem sup_mul {P : Λ → Pair Ω} {s : Finset Λ} (h : ∀ a ∈ s, Apart (P a) B) : mul (s.sup P) B = s.sup fun a => (P a).mul B := by
  simp only [sup_eq, mul]
  rw [isProduct_inf.finsetSup (h · · |>.1), isProduct_inf.finsetSup (h · · |>.2), isProduct_inf.finsetSup (h · · |>.3), ← sup_sup]; rfl

theorem In.sup {P : Λ → Pair Ω} {s : Finset Λ} (h : ∀ a ∈ s, (P a).In K) : In (s.sup P) K := by
  rw [sup_eq]; exact ⟨K.finsetSup (h · · |>.1), K.finsetSup (h · · |>.2)⟩

theorem Apart.sup {P : Λ → Pair Ω} {s : Finset Λ} (h : ∀ a, Apart (P a) B) : Apart (s.sup P) B := by
  rw [sup_eq]; constructor <;> refine isProduct_inf.indep_finsetSup fun a _ => ?_; exacts [(h a).1, (h a).2, (h a).3]

end Pair

theorem Obj.pair_mul (X Y : Obj Ω) : (X * Y).pair = X.pair.mul Y.pair := rfl
theorem Obj.In.pair {X : Obj Ω} {C} (h : X.In C) : X.pair.In C := ⟨h.1, h.2⟩
theorem Obj.pair_injective : Function.Injective (pair : Obj Ω → _) := fun _ _ e => Obj.ext congr($e.1) congr($e.2)

theorem Obj.mul_assoc {X Y Z : Obj Ω} (a : X.pair.Apart Y.pair) (b : X.pair.Apart Z.pair) (c : Y.pair.Apart Z.pair) : X * Y * Z = X * (Y * Z) :=
  pair_injective (Pair.mul_assoc a b c)

def eval (P D : Λ → Pair Ω) : Pair Ω := univ.sup fun a => (P a).mul (D a)

theorem eval_mul {P D : Λ → Pair Ω} {R : Pair Ω} (a : ∀ x, (P x).Apart (D x)) (b : ∀ x, (P x).Apart R) (c : ∀ x, (D x).Apart R) :
    (eval P D).mul R = eval (fun x => (P x).mul R) D ∧ (eval P D).mul R = eval P fun x => (D x).mul R := by
  rw [eval, Pair.sup_mul fun x _ => (b x).mul (c x)]
  exact ⟨sup_congr rfl fun x _ => Pair.mul_right_comm (a x) (b x) (c x), sup_congr rfl fun x _ => Pair.mul_assoc (a x) (b x) (c x)⟩

theorem eval_mul_eval {P D : Λ → Pair Ω} {Q E : Λ' → Pair Ω} (a : ∀ x, (P x).Apart (D x)) (b : ∀ y, (Q y).Apart (E y))
    (c : ∀ x y, (P x).Apart (Q y) ∧ (P x).Apart (E y) ∧ (D x).Apart (Q y) ∧ (D x).Apart (E y)) :
    (eval P D).mul (eval Q E) = eval (fun x : Λ × Λ' => (P x.1).mul (Q x.2)) fun x => (D x.1).mul (E x.2) := by
  have q (x y) := (c x y).1.mul (c x y).2.2.1
  have e (x y) := (c x y).2.1.mul (c x y).2.2.2
  rw [eval, eval, eval, Pair.sup_mul fun x _ => (Pair.Apart.sup fun y => (q x y).symm.mul (e x y).symm).symm, ← univ_product_univ, sup_product_left]
  refine sup_congr rfl fun x _ => ?_
  rw [Pair.mul_comm, Pair.sup_mul fun y _ => (q x y).symm.mul (e x y).symm]
  refine sup_congr rfl fun y _ => ?_
  have ⟨i, j, k, l⟩ := c x y
  rw [Pair.mul_comm, ← Pair.mul_assoc (q x y) (e x y) (b y), Pair.mul_right_comm (a x) i k, Pair.mul_assoc ((a x).mul k.symm) (j.mul (b y)) l]

def _root_.SteinbergForms.Descent.Diagram.obj (D : Diagram Ω J) (j : J) : Obj Ω := ⟨D.top j, D.bot j, D.bot_le j⟩

open Classical in
structure IsPres (P : Λ → Pair Ω) (c : Λ → J) (U : J → Set Site) (k : Class Ω) : Prop where
  mem (a) : (P a).In k
  off (a) : (P a).In (On (U (c a))ᶜ)
  free : ∑ a, rk (P a).1 ≤ rk (univ.sup fun a => (P a).1)
  support (a) : (P a).2 ≤ ({b | c a ≤ c b} : Finset Λ).sup fun b => (P b).1

theorem excess_sup_le_sum₂ {n : Type} [Finite n] (s : Finset Λ) (X : Λ → Ω.Sub n) (Y) : exc (s.sup X) Y ≤ ∑ a ∈ s, exc (X a) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [exc]
  | insert a s n i => grw [sup_insert, sum_insert n, excess_sup_le₂, i]

theorem excess_map_eq₃ {n m : Type} [Finite n] [Finite m] (f : Mat n m) (X : Ω.Sub n) (Y) : exc (X.map f) Y = exc X (Y.comap f) :=
  le_antisymm ((excess_mono₃ le_rfl ((gc f).l_u_le Y)).trans (excess_map_le₃ ..)) ((excess_mono₃ ((gc f).le_u_l X) le_rfl).trans (excess_comap_le₄ ..))

theorem exists_compl_off {k : SubField Ω} [Complete Ω] (h : k.Rich) {R T : Ω.Sub Unit} {A : Set Site} (c : A.Countable) (r : k R) (t : k T) (l : R ≤ T)
    (o : On Aᶜ R) (p : On Aᶜ T) : ∃ C, k C ∧ On Aᶜ C ∧ R ⊔ C = T ∧ rk C = exc T R := by
  obtain ⟨C, a, b, i⟩ := h.exists_isCompl_off (le_baseConstantPart r) c o
  have e : R ⊔ C ⊓ T = T := by rw [← sup_inf_assoc_of_le _ l, i.sup_eq_top, top_inf_eq]
  have := rk_sup_add_inf R (C ⊓ T)
  rw [e, ← inf_assoc, i.inf_eq_bot, bot_inf_eq, rk_bot] at this
  exact ⟨_, k.inf a t, Class.inf _ b p, e, by rw [excess_of_ge₂ l]; linarith⟩

variable [Tensor L]

def _root_.SteinbergForms.Descent.Formula.coker (φ : Formula L J) (e : GaussianFoundations.Hom L Ω) (D : Diagram Ω J) : ℝ := ∑ j, rk (φ.tgt j) * D.rank j - φ.rank e D

variable [Complete Ω] {k : SubField Ω} {U V : J → Set Site} (rich : k.Rich) (ψ : Emb L Ω) (onto : ∀ {n : Type} [Finite n] {X : Ω.Sub n}, k X → ∃ Y, ψ Y = X)
  (mono : Monotone U) (count : ∀ j, (U j).Countable) (off : ∀ {n : Type} [Finite n] {X : L.Sub n} {j}, On (U j)ᶜ (ψ X) → On (V j)ᶜ X)
include rich onto mono count off

theorem IsPres.exists_formula' {P : J → Pair Ω} (h : IsPres P id U k.toClass) {R : J → Ω.Sub Unit} (r : ∀ j, k (R j) ∧ On (U j)ᶜ (R j) ∧ R j ≤ (P j).1 ⊓ (P j).2) :
    ∃ φ : Formula L J, φ.Off V ∧ (∀ j, rk (φ.src j) ≤ exc (P j).2 (univ.sup R) ∧ rk (φ.tgt j) = exc (P j).1 (R j)) ∧
      ∀ D : Diagram Ω J, D.LiesOn U → φ.coker ψ.toHom D = (eval P fun j => (D.obj j).pair).dim / D.unit := by
  classical
  choose T kT oT eT rT using fun j => exists_compl_off rich (count j) (r j).1 (h.mem j).1 ((r j).2.2.trans inf_le_left) (r j).2.1 (h.off j).1
  let σ : Mat (J × Unit) Unit := .of (fun x _ => ∑ j, x (j, ())) (by simp)
  have sum (X : J → Ω.Sub Unit) : (Lin.Sub.pi X).map σ = univ.sup X := le_antisymm (map_le_iff.2 fun x m => Lin.Sub.mem_comap.2 (by
    simpa [σ, Finset.sum_fn] using sum_mem (t := univ) fun j z => le_sup (f := X) z (Lin.Sub.mem_pi.1 m j)))
    (Finset.sup_le fun j _ x m => Lin.Sub.mem_map.2 ⟨fun p => if p.1 = j then x () else 0, Lin.Sub.mem_pi.2 fun a => by
      by_cases e : a = j; exacts [by simpa [e], by simp [e]], by simp [σ]⟩)
  have inj : Lin.Sub.pi T ⊓ (univ.sup R).comap σ = ⊥ := by
    have a := excess_map_eq₃ σ (.pi T) (univ.sup R)
    rw [excess_eq_rank_sub_rank_inf₂ (Lin.Sub.pi T), sum, exc, sup_comm, ← sup_sup, rk_pi] at a
    simp only [Pi.sup_def, eT, rT, fun j => excess_of_ge₂ ((r j).2.2.trans inf_le_left), sum_sub_distrib] at a
    have b := excess_sup_le_sum₂ univ R ⊥; simp only [excess_bot₂] at b
    exact rk_eq_zero.1 ((rk_nonneg _).antisymm' (by linarith [h.free]))
  let Z (j) := ({b | j ≤ b} : Finset J).sup R
  let T' (j b) := if j ≤ b then T b else ⊥
  let X (j) := Lin.Sub.pi (T' j) ⊓ ((P j).2 ⊔ Z j).comap σ
  have oZ (j) : On (U j)ᶜ (Z j) := Class.finsetSup _ fun b m => On.mono (r b).2.1 (Set.compl_subset_compl.2 (mono (mem_filter.1 m).2))
  have oX (j) : On (U j)ᶜ (X j) := Class.inf _ (Class.pi _ fun b => by
    dsimp only [T']; split; exacts [On.mono (oT b) (Set.compl_subset_compl.2 (mono ‹_›)), Class.bot _]) (Class.comap _ (Class.sup _ (h.off j).2 (oZ j)))
  have mX {j x} (m : x ∈ X j) (b) : (fun i => x (b, i)) ∈ T b ∧ (¬j ≤ b → (fun i => x (b, i)) = 0) := by
    have := Lin.Sub.mem_pi.1 m.1 b; dsimp only [T'] at this; split at this; exacts [⟨this, (·.elim ‹_›)⟩, by simp [Lin.Sub.mem_bot.1 this]]
  have lX (j) : X j ≤ .pi T := fun x m => Lin.Sub.mem_pi.2 (mX m · |>.1)
  have lZ (j) : Z j ≤ univ.sup R := sup_mono (subset_univ _)
  have eX (j) : (P j).2 ≤ (X j).map σ ⊔ Z j := by
    simp only [X, map_inf_comap, sum]; rw [sup_comm _ (Z j), ← sup_inf_assoc_of_le _ le_sup_right]
    exact le_inf ((h.support j).trans (Finset.sup_le fun b m => (eT b).ge.trans (sup_le_sup (le_sup m) (le_sup_of_le (mem_univ b)
      (if_pos (mem_filter.1 m).2).ge)))) le_sup_left
  choose s es using fun j => onto (X := X j) (k.inf (Class.pi _ fun b => by dsimp only [T']; split; exacts [kT b, Class.bot _])
    (k.comap (Class.sup _ (h.mem j).2 (Class.finsetSup _ fun b _ => (r b).1))))
  choose t et using fun j => onto (kT j)
  refine ⟨⟨Unit, s, t, fun j => (ψ.le_iff).1 (by simpa [es, et] using lX j), fun {j x} p m n => ?_⟩, fun j => ⟨off (es j ▸ oX j), off (et j ▸ oT j)⟩,
    fun j => ⟨?_, by rw [← rT, ← et, ψ.rk_eq]⟩, fun D o => ?_⟩
  · have : s j ≤ ker (.pull fun _ : Unit => p) := ψ.le_iff.1 (by
      simp only [Hom.map_comap, Lax.map_bot, es]; exact fun x m => by simpa using (mX m p.1).2 n)
    simpa [funext_iff] using this m
  · have a := excess_map_eq₃ σ (X j) (univ.sup R)
    rw [excess_eq_rank_sub_rank_inf₂ (X j), le_bot_iff.1 ((inf_le_inf_right _ (lX j)).trans inj.le), rk_bot, sub_zero] at a
    rw [← ψ.rk_eq, es, ← a]; exact (excess_mono₃ (map_le_iff.2 inf_le_right) (sup_le le_rfl (lZ j))).trans (excess_sup_right_le ..)
  let A := Lin.Sub.pi fun j => T j ⊓ D.top j
  let Y := univ.sup fun j => X j ⊓ (D.top j).pow _
  let B := Lin.Sub.pi D.bot
  let K := univ.sup fun j => (P j).2 ⊓ D.top j ⊔ (P j).1 ⊓ D.bot j
  have i {n : Type} [Finite n] {j} {X : Ω.Sub n} (x : On (U j)ᶜ X) := (On.indep_compl (o j).1 x).symm
  have i' {j} {X : Ω.Sub Unit} (x : On (U j)ᶜ X) := (On.indep_compl (o j).2 x).symm
  have y : Y ≤ A := Finset.sup_le fun j _ x m => Lin.Sub.mem_pi.2 fun b => ⟨(mX m.1 b).1, by
    by_cases l : j ≤ b; exacts [D.top_mono l (mem_pow.1 m.2 (b, ())), (mX m.1 b).2 l ▸ zero_mem _]⟩
  have rK (j) : R j ⊓ D.top j ≤ K := le_sup_of_le (mem_univ j) (le_sup_of_le_left (inf_le_inf_right _ ((r j).2.2.trans inf_le_right)))
  have one : (Y ⊔ A ⊓ B).map σ ≤ K := map_le_iff.2 <| sup_le (Finset.sup_le fun j m => map_le_iff.1 (by
    grw [map_inf_pow (i (oX j)), pow_unit, show (X j).map σ ≤ _ from map_le_iff.2 inf_le_right, (i (j := j) (h.off j).2).sup_inf (i (oZ j)),
      isProduct_inf.finsetSup fun b m => i (On.mono (r b).2.1 (Set.compl_subset_compl.2 (mono (mem_filter.1 m).2)))]
    exact sup_le (le_sup_of_le m le_sup_left) (Finset.sup_le fun b m => (inf_le_inf_left _ (D.top_mono (mem_filter.1 m).2)).trans (rK b))))
    (le_trans (b := Lin.Sub.pi fun j => (P j).2 ⊓ D.top j ⊔ (P j).1 ⊓ D.bot j)
      (fun x m => Lin.Sub.mem_pi.2 fun j => le_sup_right (α := Ω.Sub Unit) ⟨(eT j).le (le_sup_right (α := Ω.Sub Unit) (Lin.Sub.mem_pi.1 m.1 j).1),
      Lin.Sub.mem_pi.1 m.2 j⟩) (map_le_iff.1 (sum _).le))
  have two : K ≤ (Y ⊔ A ⊓ B).map σ ⊔ univ.sup R := Finset.sup_le fun j m => by
    grw [eX j, (i (Class.map _ (oX j))).sup_inf (i (oZ j)), ← eT j, (i' (r j).2.1).sup_inf (i' (oT j))]
    refine sup_le (sup_le_sup ?_ (inf_le_left.trans (lZ j))) (sup_le (le_sup_of_le_right (inf_le_left.trans (le_sup m))) (le_sup_of_le_left ?_))
    · rw [← pow_unit (D.top j), ← map_inf_pow (i (oX j))]; exact Lin.Sub.map_mono _ (le_sup_of_le_left (le_sup_of_le m le_rfl))
    exact (le_sup (f := fun j => T j ⊓ D.bot j) m).trans ((sum _).ge.trans (Lin.Sub.map_mono _ (le_sup_of_le_right fun x m =>
      have m := Lin.Sub.mem_pi.1 m; ⟨Lin.Sub.mem_pi.2 fun j => ⟨(m j).1, D.bot_le j (m j).2⟩, Lin.Sub.mem_pi.2 fun j => (m j).2⟩)))
  have three : exc A (K.comap σ) = exc A (B ⊔ Y) := excess_congr₃ <| le_antisymm (fun x m => ⟨m.1, by
    obtain ⟨_, ⟨z, a, rfl⟩, b, c, e⟩ := Lin.Sub.mem_sup.1 (two m.2)
    have l := sub_mem (H := A) m.1 (sup_le y inf_le_left a)
    obtain rfl : x = z := sub_eq_zero.1 (inj.le ⟨Lin.Sub.mem_pi.2 fun j => (Lin.Sub.mem_pi.1 l j).1, Lin.Sub.mem_comap.2 (by simpa [← e] using c)⟩)
    exact (show Y ⊔ A ⊓ B ≤ B ⊔ Y from sup_le le_sup_right (inf_le_right.trans le_sup_left)) a⟩)
    (le_inf inf_le_left (by rw [← inf_sup_assoc_of_le _ y, sup_comm]; exact map_le_iff.1 one))
  have four : (eval P fun j => (D.obj j).pair).dim = exc (A.map σ) K := by
    rw [eval, Pair.sup_eq, sum]; refine congrArg (rk · - rk K) (le_antisymm (sup_le (Finset.sup_le fun j m => ?_) le_sup_right)
      (sup_le_sup_right (sup_mono_fun fun j _ => inf_le_inf_right _ (le_sup_right.trans (eT j).le)) _))
    change (P j).1 ⊓ D.top j ≤ _
    rw [← eT j, (i (r j).2.1).sup_inf (i (oT j)), sup_comm]; exact sup_le_sup (le_sup_of_le m le_rfl) (rK j)
  have five : exc A B = ∑ j, rk (t j) * exc (D.top j) (D.bot j) := by
    rw [excess_eq_rank_sub_rank_inf₂, show A ⊓ B = .pi fun j => T j ⊓ D.bot j by
      ext; simp only [A, B, Lin.Sub.mem_inf, Lin.Sub.mem_pi, ← forall_and]; exact forall_congr' fun j => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, D.bot_le j h.2⟩, h.2⟩⟩]
    simp only [A, rk_pi, (i (oT _)).rk_inf, (i' (oT _)).rk_inf, excess_of_ge₂ (D.bot_le _), ← ψ.rk_eq (t _), et, mul_sub, sum_sub_distrib]
  rw [four, excess_map_eq₃, three, eq_sub_of_add_eq (exc_eq_exc_sup_add y B).symm, five]
  simp [Formula.coker, Formula.rank, Diagram.rank, es, sub_div, sum_div, mul_div_assoc, Y, B]

theorem IsPres.exists_formula {P : Λ → Pair Ω} {c : Λ → J} (h : IsPres P c U k.toClass) {R : Λ → Ω.Sub Unit}
    (r : ∀ a, k (R a) ∧ On (U (c a))ᶜ (R a) ∧ R a ≤ (P a).1 ⊓ (P a).2) : ∃ φ : Formula L J, φ.Off V ∧
      (∀ w : J → ℝ, 0 ≤ w → φ.size w ≤ ∑ a, w (c a) * (exc (P a).2 (univ.sup R) + exc (P a).1 (R a))) ∧
        ∀ D : Diagram Ω J, D.LiesOn U → φ.coker ψ.toHom D = (eval P fun a => (D.obj (c a)).pair).dim / D.unit := by
  classical
  let s (j) : Finset Λ := {a | c a = j}
  have e {j a} (m : a ∈ s j) : c a = j := (mem_filter.1 m).2
  have own (a) : a ∈ s (c a) := by simp [s]
  have all {α : Type} [SemilatticeSup α] [OrderBot α] (f : Λ → α) : (univ.sup fun j => (s j).sup f) = univ.sup f :=
    le_antisymm (Finset.sup_le fun _ _ => sup_mono (subset_univ _)) (Finset.sup_le fun a _ => le_sup_of_le (mem_univ _) (le_sup (own a)))
  have p : IsPres (fun j => (s j).sup P) id U k.toClass := by
    refine ⟨fun j => .sup fun a _ => h.mem a, fun j => .sup fun a m => e m ▸ h.off a, ?_, fun j => ?_⟩ <;> simp only [Pair.sup_eq]
    · rw [all]; refine le_trans ?_ h.free
      rw [← sum_fiberwise univ c]; exact sum_le_sum fun j _ => by simpa only [excess_bot₂] using excess_sup_le_sum₂ (s j) (fun a => (P a).1) ⊥
    exact Finset.sup_le fun a m => (h.support a).trans (Finset.sup_le fun b n => le_sup_of_le (b := c b) (by simpa [e m] using n) (le_sup_of_le (own b) le_rfl))
  obtain ⟨φ, a, b, d⟩ := p.exists_formula' rich ψ onto mono count off (R := fun j => (s j).sup R) fun j =>
    ⟨Class.finsetSup _ fun a _ => (r a).1, Class.finsetSup _ fun a m => e m ▸ (r a).2.1, by
      rw [Pair.sup_eq]; exact le_inf (sup_mono_fun fun a _ => (r a).2.2.trans inf_le_left) (sup_mono_fun fun a _ => (r a).2.2.trans inf_le_right)⟩
  refine ⟨φ, a, fun w n => ?_, fun D o => (d D o).trans ?_⟩
  · rw [← sum_fiberwise univ c]; refine sum_le_sum fun j _ => ?_
    rw [sum_congr rfl fun a m => by rw [e m], ← mul_sum, sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (add_le_add ((b j).1.trans ?_) ((b j).2.trans_le ?_)) (n j) <;> rw [Pair.sup_eq]
    exacts [all R ▸ excess_sup_le_sum₂ .., (excess_sup_le_sum₂ ..).trans (sum_le_sum fun a m => excess_mono₃ le_rfl (le_sup m))]
  rw [eval, eval, ← all fun a => (P a).mul _]; congr 3 with j : 1
  rw [Pair.sup_mul fun a m => (h.off a).apart (e m ▸ o j)]; exact sup_congr rfl fun a m => by rw [e m]

end SteinbergForms.ModuleWords
