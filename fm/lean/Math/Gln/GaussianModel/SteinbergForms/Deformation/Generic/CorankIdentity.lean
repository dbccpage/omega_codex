import Gln.GaussianModel.SteinbergForms.Deformation.ColengthCost.Corank
import Gln.GaussianModel.SteinbergForms.Theta.SolutionJets

noncomputable section
namespace SteinbergForms.Deform
open Filter Topology GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half Function Lin.Sub

variable {σ : Scale} {K : Lin} [Tensor K] {α ι : Type} [Fintype α] [Finite ι] {S : Set Site}

theorem exc_map_eq_exc_comap₃ {κ : Type} [Finite κ] (f : GaussianFoundations.Mat ι κ) (X : K.Sub ι) (Y) : exc (X.map f) Y = exc X (Y.comap f) := by
  have := rk_exact f (X ⊓ Y.comap f)
  rw [map_inf_comap, inf_assoc, inf_eq_right.2 (comap_mono f bot_le)] at this
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [rk_exact f X]

def combine (L : α → K.Sub Unit) (Y : α → K.Sub ι) : K.Sub ι := Finset.univ.sup fun a => Y a ⊓ (L a).pow ι

theorem combine_sup {L : α → K.Sub Unit} {Y Z : α → K.Sub ι} (l : ∀ a, On Sᶜ (L a)) (y : ∀ a, On S (Y a)) (z : ∀ a, On S (Z a)) :
    combine L (Y ⊔ Z) = combine L Y ⊔ combine L Z := by
  rw [combine, combine, combine, ← Finset.sup_sup]
  exact Finset.sup_congr rfl fun a _ => sup_inf_pow (On.indep_compl (y a) (l a)) (On.indep_compl (z a) (l a))

theorem combine_map {L Y : α → K.Sub Unit} (l : ∀ a, On Sᶜ (L a)) (y : ∀ a, On S (Y a)) (f : GaussianFoundations.Mat Unit ι) :
    (combine L fun a => (Y a).map f) = (combine L Y).map f := by
  rw [combine, combine, Finset.apply_sup_eq_sup_comp (Lin.Sub.map f) (fun _ _ => Lin.Sub.map_sup ..) (by simp)]
  exact Finset.sup_congr rfl fun a _ => (map_inf_pow (On.indep_compl (y a) (l a)) f).symm

theorem combine_pi (L : α → K.Sub Unit) (Y : ι → α → K.Sub Unit) : (combine L fun a => .pi (Y · a)) = .pi fun i => combine L (Y i) := by
  unfold combine
  induction (Finset.univ : Finset α) using Finset.cons_induction with
  | empty => simp
  | cons a s _ h =>
    simp only [Finset.sup_cons, h, pi_sup]; congr 1; ext x; simp [mem_pow, forall_and, Unique.forall_iff]

variable [ValuedField K]

theorem exists_combine [Nonempty ι] (Y : α → K.Sub ι) : ∃ Z : α → K.Sub Unit, ∀ᶠ S in Site.large, ∀ L : α → K.Sub Unit, (∀ a, On Sᶜ (L a)) →
    rk (combine L Y) = Nat.card ι * rk (combine L Z) := by
  obtain ⟨S, c, y⟩ := exists_on_family Y
  obtain ⟨Φ, p, o⟩ : ∃ Φ : K.Sub (ι ⊕ Unit), IsPacking Φ ∧ On Sᶜ Φ :=
    let ⟨Φ, p, _⟩ := (IsRich.out (k := K)).packings ι; let ⟨g, o⟩ := exists_on_compl c Φ; ⟨_, p.perm g, o⟩
  obtain ⟨T, t, f⟩ := exists_on Φ
  refine ⟨fun a => pack Φ (Y a), S ∪ T, c.union t, fun U u _ L l => ?_⟩
  have i (a) : Indep Φ (L a) := On.indep_compl (On.mono f (Set.union_subset_iff.1 u).2) (l a)
  have j (a) : Indep (Y a ⊓ (L a).pow ι) Φ := by have := i a; have := y a; sites
  have (s : Finset α) : Indep (s.sup fun a => Y a ⊓ (L a).pow ι) Φ ∧ pack Φ (s.sup fun a => Y a ⊓ (L a).pow ι) = s.sup fun a => pack Φ (Y a) ⊓ (L a).pow Unit := by
    induction s using Finset.cons_induction with
    | empty => simp [p.packs.pack_bot]
    | cons a s _ h => simp only [Finset.sup_cons]; exact ⟨(j a).sup_left h.1, by rw [p.packs.pack_sup (j a).base h.1.base, h.2, p.packs.pack_inf_pow (i a)]⟩
  rw [combine, combine, ← (this _).2, p.rk_pack (this _).1, mul_div_cancel₀ _ (mod_cast Nat.card_pos.ne')]

theorem exists_inter [Nonempty ι] (X : α → K.Sub Unit) (Y : ι → α → K.Sub Unit) : ∃ Z Z' : α → K.Sub Unit, ∀ᶠ S in Site.large, ∀ L : α → K.Sub Unit,
    (∀ a, On Sᶜ (L a)) → exc (combine L X) (inter fun i => combine L (Y i)) = Nat.card ι * (rk (combine L Z) - rk (combine L Z')) := by
  let f : GaussianFoundations.Mat Unit (ι × Unit) := .pull Prod.snd
  obtain ⟨Z, a⟩ := exists_combine ((fun a => (X a).map f) ⊔ fun a => .pi (Y · a))
  obtain ⟨Z', b⟩ := exists_combine fun a => Lin.Sub.pi (Y · a)
  refine ⟨Z, Z', ?_⟩
  filter_upwards [a, b, eventually_all.2 fun a => eventually_on (X a), eventually_all.2 fun a => eventually_on (Lin.Sub.pi (Y · a))] with S a b x y L l
  simp only [Nat.card_prod, Nat.card_unique, mul_one] at a b
  rw [mul_sub, ← a L l, ← b L l, combine_sup l (fun a => Class.map _ (x a)) y, combine_map l x, combine_pi, ← exc, exc_map_eq_exc_comap₃]
  congr 1; ext x; simp [f]

variable [SteinbergRankThree.Datum] [AdicField σ K] [DecidableEq α]

namespace Fibre
variable (p q : Fibre σ α) (Y : α → K.Sub Unit) (a : α) {Z Z' : K.Sub Unit} {R : Chart p.Row}

def gain (Z : K.Sub Unit) : ℝ := p.corank (update Y a ⊥) - p.corank (update Y a Z)

def Holds (Z : K.Sub Unit) : Prop := p.gain Y a ⊤ - p.gain Y a Z = p.share K a * (1 - rk Z)

theorem spanned_update (Z) : p.spanned R (update Y a Z) = (ordMap K R (p.gen a)).range ⊓ Z ⊔ p.spanned R (update Y a ⊥) := eq_of_forall_ge_iff fun N => by
  simp only [spanned, sup_le_iff, Finset.sup_le_iff, Finset.mem_univ, forall_const, forall_update_iff _ fun b X => (ordMap K R (p.gen b)).range ⊓ X ≤ N]
  simp; tauto

theorem spanned_single [IsEmpty p.Rel] : (p.spanned R fun b => if b = a then ⊤ else ⊥) = (ordMap K R (p.gen a)).range := by
  simpa [spanned, update_apply] using p.spanned_update (K := K) (R := R) ⊥ a ⊤

theorem share_eq [IsEmpty p.Rel] (e : ordOp K R (fun _ => 1) = 1) : p.share K a = p.size * rk (ordMap K R (p.gen a)).range := by
  rw [share, p.corank_eq e fun b => by split_ifs <;> simp, spanned_single]; ring

theorem share_nonneg [IsEmpty p.Rel] : 0 ≤ p.share K a := by
  obtain ⟨R, -, e⟩ := p.toSpace.exists_chart K Set.countable_empty
  rw [p.share_eq a e]; exact mul_nonneg p.size_pos.le (rk_nonneg _)

theorem share_le : p.share K a ≤ p.size := sub_le_self _ (p.corank_nonneg _)

variable {Y}

theorem gain_eq (e : ordOp K R (fun _ => 1) = 1) (y : ∀ b, On (↑R.sites)ᶜ (Y b)) (z : On (↑R.sites)ᶜ Z) :
    p.gain Y a Z = p.size * exc ((ordMap K R (p.gen a)).range ⊓ Z) (p.spanned R (update Y a ⊥)) := by
  have o {Z} (z : On (↑R.sites)ᶜ Z) (b) : On (↑R.sites)ᶜ (update Y a Z b) := by rw [update_apply]; split_ifs; exacts [z, y b]
  rw [gain, p.corank_eq e (o z), p.corank_eq e (o (by simp)), p.spanned_update Y a Z, exc]; ring

theorem gain_mono (l : Z ≤ Z') : p.gain Y a Z ≤ p.gain Y a Z' := sub_le_sub_left (p.corank_anti (update_mono l)) _

theorem gain_sup_le (Z Z') : p.gain Y a (Z ⊔ Z') ≤ p.gain Y a Z + p.gain Y a Z' := by
  obtain ⟨R, e, o⟩ := p.exists_chart (Sum.elim Y fun b => cond b Z Z')
  have y := fun b => o (.inl b)
  have z : On _ Z := o (.inr true)
  have z' : On _ Z' := o (.inr false)
  rw [p.gain_eq (Y := Y) a e y z, p.gain_eq (Y := Y) a e y z', p.gain_eq (Y := Y) a e y (Class.sup _ z z'), ← mul_add, Indep.inf_sup (by sites) (by sites)]
  exact mul_le_mul_of_nonneg_left (excess_sup_le₂ ..) p.size_pos.le

variable (Y) in
theorem exists_subspace_corank_bound : ∃ T : Fin 4 → α ⊕ α → K.Sub Unit, ∀ (p q : Fibre σ α) [IsEmpty p.Rel] [IsEmpty q.Rel] (Δ : ℝ),
    Δ = 3 * ((p.tens q).corank (T 0) - (p.tens q).corank (T 1) + (p.tens q).corank (T 2) - (p.tens q).corank (T 3)) →
      (∀ Z, p.Holds Y a Z → q.gain Y a Z = 0 → Δ ≤ 0) ∧
        ∀ δ ≥ 0, ∀ ε > 0, Δ ≤ δ * ε → ∃ X, q.gain Y a X ≤ δ ∧ p.share K a * (1 - rk X) ≤ p.gain Y a ⊤ + ε := by
  let j (b) : K.Sub Unit := if b = a then ⊤ else ⊥
  obtain ⟨T₁, T₀, x⟩ := exists_inter (Sum.elim j ⊥) ![Sum.elim (update Y a ⊥) ⊥, Sum.elim ⊥ j, Sum.elim ⊥ (update Y a ⊥)]
  obtain ⟨T₂, T₃, y⟩ := exists_inter (Sum.elim j ⊥) ![Sum.elim (update Y a ⊥) ⊥, Sum.elim ⊥ j, Sum.elim ⊥ j]
  obtain ⟨S, c, x, y, o, w⟩ := Site.exists_large (x.and (y.and ((eventually_all.2 fun a => eventually_on (Y a)).and
    (eventually_all.2 fun k => eventually_all.2 fun b => eventually_on (![T₀, T₁, T₂, T₃] k b)))))
  refine ⟨![T₀, T₁, T₂, T₃], fun p q _ _ Δ h => ?_⟩
  have ps := p.size_pos
  have key (X : K.Sub Unit) : ∃ I, p.size * q.gain Y a I = Δ ∧ p.size * rk I = p.share K a - p.gain Y a ⊤ ∧
      p.size * rk (I ⊓ X) = p.share K a * rk X - p.gain Y a X := by
    obtain ⟨U, u, z⟩ := exists_on X
    obtain ⟨R, d, e⟩ := p.toSpace.exists_chart K (c.union u)
    obtain ⟨R', d', e'⟩ := q.toSpace.exists_chart K (c.union R.sites.countable_toSet)
    rw [Set.disjoint_union_left] at d d'
    have k := fun b => On.compl (o b) d.1.symm
    have r : On R.sites (ordMap K R (p.gen a)).range := by sites
    refine ⟨(ordMap K R (p.gen a)).range ⊓ p.spanned R (update Y a ⊥), ?_, ?_, ?_⟩
    · have t := Finset.disjoint_coe.1 d'.2
      let L (b) := (ordMap K (R.tens R' t) ((p.tens q).gen b)).range
      have l (b) : On Sᶜ (L b) := by obtain ⟨_, -⟩ := d; obtain ⟨_, -⟩ := d'; unfold L; sites
      have f (Z) : (p.tens q).spanned (R.tens R' t) Z = combine L Z := by simp [spanned, combine, L, inf_comm]
      have g (Z Z' : α → K.Sub Unit) (z : ∀ b, On S (Z b)) (z' : ∀ b, On S (Z' b)) : combine L (Sum.elim Z Z') = p.spanned R Z ⊔ q.spanned R' Z' := by
        have := congrArg (span ·) (p.sum_tens (Y := fun b => lat (Sum.elim Z Z' b)) q e e' t)
        simp only [Hom.map_sup] at this
        rw [span_sum, span_sum, span_sum, f] at this
        · simpa using this
        exacts [fun b => lies_lat.2 (On.compl (z' b) d'.1.symm), fun b => lies_lat.2 (On.compl (z b) d.1.symm),
          fun b => lies_lat.2 (On.compl (T := S) (by cases b; exacts [z _, z' _]) (by simpa using ⟨d.1.symm, d'.1.symm⟩))]
      have n (b) : On S (update Y a ⊥ b) := by rw [update_apply]; split_ifs <;> simp [o]
      have m (b) : On S (j b) := by unfold j; split_ifs <;> simp
      have i (A : Fin 3 → K.Sub Unit) : inter A = A 0 ⊓ A 1 ⊓ A 2 := by ext; simp [Fin.forall_fin_succ, and_assoc]
      specialize x L l; specialize y L l
      have b (p : Fibre σ α) [IsEmpty p.Rel] (R) : p.spanned (K := K) R ⊥ = ⊥ := by simp [spanned]
      simp only [i, Matrix.cons_val, g _ ⊥ n (by simp), g _ ⊥ m (by simp), g ⊥ _ (by simp) n, g ⊥ _ (by simp) m, b, sup_bot_eq, bot_sup_eq,
        inf_right_idem, Nat.card_fin] at x y
      rw [show ∀ a b c : K.Sub Unit, exc a (b ⊓ c) = exc a b + exc (a ⊓ b) c from fun _ _ _ => by simp [excess_eq_rank_sub_rank_inf₂, inf_assoc], y] at x
      simp only [j, spanned_single] at x
      have v := fun k => (p.tens q).corank_eq (R := R.tens R' t) (ordOp_eq_one.2 (chart_one_tens (ordOp_eq_one.1 e) (ordOp_eq_one.1 e') t))
        fun b => On.compl (w k b) (by simpa using ⟨d.1.symm, d'.1.symm⟩)
      have s : On (S ∪ R.sites) (p.spanned R (update Y a ⊥)) := by
        simpa [p.span_sum fun b => lies_lat.2 (On.compl (n b) d.1.symm)] using
          Lies.span (p.lies_sum (R := R) (S := S ∪ R.sites) (by simp) fun b => lies_lat.2 (On.inl (n b)))
      rw [h, v, v, v, v, q.gain_eq a e' (fun b => On.compl (o b) d'.1.symm) (On.compl (Class.inf _ (On.inr r) s) (Set.disjoint_union_left.2 d').symm),
        inf_comm, inf_assoc]
      simp only [f, Matrix.cons_val]; push_cast at x; linear_combination p.size * q.size * x
    · rw [p.gain_eq a e k (by simp), p.share_eq a e, inf_top_eq, excess_eq_rank_sub_rank_inf₂]; ring
    · rw [p.gain_eq a e k (On.compl z d.2.symm), p.share_eq a e, excess_eq_rank_sub_rank_inf₂, (On.indep r z d.2.symm).rk_inf, inf_right_comm]; ring
  refine ⟨fun Z in' z => ?_, fun δ d ε e l => ?_⟩
  · obtain ⟨I, rfl, x, y⟩ := key Z
    have : I ≤ Z := excess_eq_zero₂.1 (mul_left_cancel₀ ps.ne' (by rw [excess_eq_rank_sub_rank_inf₂]; unfold Holds at in'; linarith))
    grw [q.gain_mono a this, z, mul_zero]
  by_contra! no
  have (n : ℕ) : ∃ X, q.gain Y a X ≤ δ * rk X ∧ n * ε ≤ p.size * rk X := by
    induction n with
    | zero => exact ⟨⊥, by simp [gain]⟩
    | succ n k =>
      obtain ⟨X, g, r⟩ := k
      obtain ⟨I, rfl, x, y⟩ := key X
      have : p.size * rk X + ε ≤ p.size * rk (I ⊔ X) := by
        have := congrArg (p.size * ·) (rk_sup_add_inf I X)
        have z : 0 ≤ p.gain Y a X := (sub_self _).ge.trans (p.gain_mono a bot_le)
        linarith [no X (g.trans (mul_le_of_le_one_right d (rk_le_one X)))]
      exact ⟨I ⊔ X, le_of_mul_le_mul_left (by grw [q.gain_sup_le, g]; nlinarith) ps, by push_cast; linarith⟩
  obtain ⟨n, l⟩ := exists_nat_gt (p.size / ε)
  obtain ⟨X, -, r⟩ := this n
  rw [div_lt_iff₀ e] at l; nlinarith [rk_le_one X]

def marks (Y : α → K.Sub Unit) (b : Option (Option α)) : K.Sub Unit := b.elim ⊤ (·.elim ⊥ Y)

namespace Computes
variable {p : Fibre σ (Option (Option α))} {c : Theta.Config K (Option α)} (h : p.Computes c)
include h

theorem share_eq : p.share K (some none) = c.mass := by
  have := (h fun b => b.elim ⊤ ⊥).1
  rw [share, show (fun b => if b = some none then (⊤ : K.Sub Unit) else ⊥) = fun a : Option (Option α) => a.elim ⊥ fun b => b.elim ⊤ ⊥ by
    ext1 (_ | _ | _) <;> simp, this]
  simp [Theta.Config.mass]

theorem gain_eq (Y Z) : p.gain (marks Y) (some none) Z = c.countIn Y ⊥ + c.mass * rk Z - c.countIn Y Z := by
  have e (Z) : update (marks Y) (some none) Z = fun a => a.elim ⊤ (·.elim Z Y) := by ext1 (_ | _ | _) <;> simp [marks]
  simp only [gain, e, Theta.Config.countIn, (h _).2, (h _).1]; simp [Theta.Config.mass]; ring

theorem holds (l : c.span Y ≤ Z) : p.Holds (marks Y) (some none) Z := by
  rw [Holds, h.gain_eq, h.gain_eq, h.share_eq, Theta.Config.span_le.1 l]; simp; ring

theorem gain_eq_zero (f : c.Fills Y Z) : p.gain (marks Y) (some none) Z = 0 := by rw [h.gain_eq, f, sub_self]

end Computes
end Fibre
end SteinbergForms.Deform
