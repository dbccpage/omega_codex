import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.Jets
import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.Formulas

noncomputable section
namespace RankTwoForms.Integers.Frobenius
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology Legs.Exact
open scoped Kronecker
open Fintype (card)

section
variable {Ω : Lin} [Tensor Ω] {f g : Ω.Map Unit Unit} {A B : Set Site}

theorem mem_of_on {X : Ω.Sub Unit} (h : (On A).HasMap f) (k : On Aᶜ X) {x} (m : x ∈ X) : f x ∈ X := mem_of_rk_tens (Tensor.rk_tens h k) m

theorem commute_of_on (h : (On A).HasMap f) (k : (On B).HasMap g) (d : Disjoint A B) (x) : g (f x) = f (g x) :=
  Lin.Map.mem_graph.1 (mem_of_rk_tens (x := Sum.elim x (g x)) (Tensor.rk_tens h (On.mono k d.subset_compl_left)) (Lin.Map.mem_graph.2 rfl))

theorem rk_mul_sub (f g f' g' : Ω.Map Unit Unit) : rk (f * g - f' * g').range ≤ rk (f - f').range + rk (g - g').range := by
  grw [← sub_add_sub_cancel _ (f' * g), ← sub_mul, ← mul_sub, Lin.Map.range, Lin.Map.rk_image_add_le]
  simp only [Lin.Map.mul_eq_comp, Lin.Map.image_comp]
  exact add_le_add (rk_mono (Lin.Map.image_mono _ le_top)) (Lin.Map.rk_image_le ..)

end

variable {τ : Scale} {L Ω : Lin} [World L] [Tensor Ω] {W : AllFields τ L}

namespace Setting
variable (S : Setting Ω W) (p : RayPrime) (T : Set Site)

abbrev Λ : Level S.Mq := ⟨fun j => S.q j, S.M, S.linear.short, S.level⟩

theorem linear_of_ratio {Q : Width τ} {x} (r : S.M.Ratio Q x) : Q.Linear := (exists_nat_gt x).elim fun k l =>
  ⟨(S.linear.short.mul k).mono ((eventually_lt r (S.M.ratio_mul k S.M.ratio_self) (by simpa)).mono fun _ => le_of_lt)⟩

instance : S.Mc.Linear := S.linear_of_ratio S.ratio_c
instance : S.Mz.Linear := S.linear_of_ratio S.ratio_z
instance (j) : (S.Mq j).Linear := ⟨(S.linear.short.mul _).mono ((S.level j).mono fun _ => le_of_eq)⟩

abbrev two (j) := (Factor.of (S.Q' j)).tens (.of (S.Q j)) (Factor.disjoint_of (S.Q_Q' j).symm)

theorem two_le (j) : ↑(S.two j).chart.sites ⊆ S.lines := by simpa using! And.intro (S.Q'_le j) (S.Q_le j)

def limits : Subring (S.J → L.Map Unit Unit) where
  carrier := {f | ∀ ε > 0, ∃ g ∈ Subring.closure {f | S.Letter p T f}, ∀ j, rk (f j - g j).range ≤ ε}
  zero_mem' _ p := ⟨0, zero_mem _, by simp [p.le]⟩
  one_mem' _ p := ⟨1, one_mem _, by simp [p.le]⟩
  mul_mem' a b ε p := let ⟨_, m, h⟩ := a _ (half_pos p); let ⟨_, n, k⟩ := b _ (half_pos p)
    ⟨_, mul_mem m n, fun j => (rk_mul_sub ..).trans (by linarith [h j, k j])⟩
  add_mem' a b ε p := let ⟨_, m, h⟩ := a _ (half_pos p); let ⟨_, n, k⟩ := b _ (half_pos p)
    ⟨_, add_mem m n, fun j => by rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]; exact (Lin.Map.rk_image_add_le ..).trans (by linarith [h j, k j])⟩
  neg_mem' {f} a ε p := let ⟨g, m, h⟩ := a _ p; ⟨_, neg_mem m, fun j => le_trans (by simpa using rk_mul_sub (-1) (f j) (-1) (g j)) (h j)⟩

variable {S p T} in
theorem Letter.mem {f} (h : S.Letter p T f) : f ∈ S.limits p T := fun _ p => ⟨f, Subring.subset_closure h, by simp [p.le]⟩

theorem mem_limits {f} (h : ∀ ε > 0, ∃ g ∈ S.limits p T, ∀ j, rk (f j - g j : L.Map _ _).range ≤ ε) : f ∈ S.limits p T := fun ε p =>
  let ⟨g, m, a⟩ := h _ (half_pos p)
  (m _ (half_pos p)).imp fun _ b => ⟨b.1, fun j => by rw [← sub_add_sub_cancel _ (g j)]; exact (Lin.Map.rk_image_add_le ..).trans (by linarith [a j, b.2 j])⟩

theorem t_ne (j) : S.t j ≠ 0 := fun e => by simpa [e, (S.q j).2.ne_zero] using (S.val_t j).symm

theorem admissible_scaling (s : ℤ) (j) : Adic.Admissible fun i => Matrix.diagonal fun k : Fin (S.Mc i) => S.t j ^ (s * k.1) := by
  simp only [zpow_mul, zpow_natCast]; exact (Digits.pow _ (Width.Linear.short (Q := S.Mc)) fun _ k _ => k.2.le).ite

theorem scaling_mul {s s'} (e : s + s' = 0) (j) : S.scaling s j * S.scaling s' j = 1 := by
  rw [scaling, scaling, ← op_mul _ _ (S.admissible_scaling ..) (S.admissible_scaling ..)]
  simpa [← zpow_add₀ (S.t_ne j), ← add_mul, e] using (Factor.of S.C).full

def intrinsic : Subring (Ω.Map Unit Unit) :=
  have one : S.Intrinsic p T 1 := ⟨1, fun _ => one_mem _, by simpa [scaling_mul] using .one⟩
  .mk' {U | S.Intrinsic p T U} ⟨⟨{U | S.Intrinsic p T U}, fun ⟨f, m, h⟩ ⟨g, n, k⟩ => ⟨f * g, fun _ => mul_mem (m _) (n _), by
      simpa [mul_assoc, ← mul_assoc (S.scaling (-1) _), scaling_mul] using h.mul k⟩⟩, one⟩
    (.ofSub {U | S.Intrinsic p T U} ⟨1, one⟩ fun _ ⟨f, m, h⟩ _ ⟨g, n, k⟩ => ⟨f - g, fun _ => sub_mem (m _) (n _), by
      simpa [mul_sub, sub_mul, ← sub_eq_add_neg] using h.sub k⟩) rfl rfl

variable {Ψ : ℕ → S.J → L.Map Unit Unit} {U : Ω.Map Unit Unit}

theorem mem_intrinsic (m : ∀ n, Ψ n ∈ S.limits p T) (h : S.HasValue (fun j => S.scaling 1 j * Ψ (S.n j) j * S.scaling (-1) j) U) : U ∈ S.intrinsic p T := by
  choose g m l using fun n => m n _ (Nat.one_div_pos_of_nat (n := n))
  refine ⟨g, m, h.of_rk (tendsto_one_div_add_atTop_nhds_zero_nat.comp S.tendsto_n) (.of_forall fun j => le_trans ?_ (l (S.n j) j))⟩
  grw [rk_mul_sub, rk_mul_sub]
  simpa [Lin.Map.dist_graph] using (dist_comm (g (S.n j) j).graph (Ψ (S.n j) j).graph).le

theorem mem_intrinsic_of_off (m : ∀ n, Ψ n ∈ S.limits p T) (off : ∀ j, (On S.C.sitesᶜ).HasMap (Ψ (S.n j) j)) (h : S.HasValue (fun j => Ψ (S.n j) j) U) :
    U ∈ S.intrinsic p T := S.mem_intrinsic p T m <| by
  have comm (j) : S.scaling 1 j * Ψ (S.n j) j = Ψ (S.n j) j * S.scaling 1 j :=
    Lin.Map.ext (commute_of_on (off j) (Matrices.on_act _ _ (S.admissible_scaling ..)) disjoint_compl_left)
  simpa [comm, mul_assoc, scaling_mul]

def words : Words S.Mq p where
  ring := {
    carrier := {a | (∀ j, Adic.Admissible (a j)) ∧ (fun j => act W (S.two j).chart (a j)) ∈ S.limits p T}
    zero_mem' := ⟨fun _ => .zero, by convert zero_mem (S.limits p T); exact op_zero ..⟩
    one_mem' := ⟨fun _ => .one, by convert one_mem (S.limits p T); exact Factor.full _⟩
    mul_mem' a b := ⟨fun j => (a.1 j).mul (b.1 j) Small.poly, by convert mul_mem a.2 b.2; exact op_mul _ _ (a.1 _) (b.1 _)⟩
    add_mem' a b := ⟨fun j => (a.1 j).add (b.1 j), by convert add_mem a.2 b.2; exact op_add _ _ (a.1 _) (b.1 _)⟩
    neg_mem' a := ⟨fun j => (a.1 j).neg, by convert neg_mem a.2; exact Matrices.act_neg _ _ (a.1 _)⟩ }
  short _ := Width.Linear.short
  admissible := And.left
  closed a h := ⟨a, S.mem_limits p T fun ε pos => let ⟨_, m, l⟩ := h ε pos; ⟨_, m.2, fun j => by
    rw [← act_sub _ (a j) (m.1 j)]; exact Factor.rk_le _ ((a j).sub (m.1 j)) (by simpa [sq] using l j)⟩⟩
  proj {b v c} m hv hc l := by
    obtain ⟨⟨x, r⟩, y, s⟩ := And.intro hv hc
    obtain ⟨j⟩ := nonempty_of_neBot (S.𝒰 : Filter S.J)
    have a (j) : Adic.Admissible fun i => projAt (S.Mq j i) b (v j i) (c j i) := admissible_centre Width.Linear.short (Digits.proj Width.Linear.short (l j))
    have le := Width.ratio_le _ (Width.ratio_add _ (r j) (s j)) (Width.ratio_self _) (l j)
    refine ⟨⟨fun j => (a j).kronecker .one, Letter.mem (.right (mem_integers_iff_abv_le_one.1 m) (Width.ratio_nonneg _ (r j)) (Width.ratio_nonneg _ (s j)) le fun j => ?_)⟩,
      fun j => .kronecker .one (a j), Letter.mem (.left (mem_integers_iff_abv_le_one.1 m) (Width.ratio_nonneg _ (r j)) (Width.ratio_nonneg _ (s j)) le fun j => ?_)⟩
    all_goals simp only [Factor.act_left _ _ _ (a j), Factor.act_right _ _ _ (a j)]; exact isProj _ (r j) (s j) (l j)

variable {α : τ → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

theorem const_mem (G : Factor W α) (l : ↑G.chart.sites ⊆ T) {a} (h : Const p a) : (fun _ => act W G.chart a) ∈ S.limits p T :=
  let ⟨F, s, e⟩ := G.exists_frame
  e a ▸ Letter.mem (.matrix F (s ▸ l) (h.1.submatrix ..) fun _ _ _ => mem_integers_iff_abv_le_one.1 (h.2 _ _ _))

theorem formula_mem (G : Factor W α) (l : ↑G.chart.sites ⊆ T) (d : ∀ j, Disjoint (G.chart.sites : Set Site) (S.two j).chart.sites) {sz a}
    (size : ∃ C : ℕ, ∀ᶠ i in τ.𝒰, sz i ≤ C * card (α i)) (h : (S.words p T).Formula (α := α) (β := α) sz a) :
    (fun j => act W (G.tens (S.two j) (d j)).chart (a j)) ∈ S.limits p T := S.mem_limits p T fun ε pos => by
  obtain ⟨C, size⟩ := size
  obtain ⟨b, e, near⟩ := h.near (ε := ε / (C + 1)) (by positivity)
  refine ⟨fun j => act W (G.tens (S.two j) (d j)).chart (b j), ?_, fun j => ?_⟩
  · clear near
    induction e with
    | base a b => simp only [Factor.act_tens _ _ _ a.1 (b.1 _)]; exact mul_mem (S.const_mem p T G l a) b.2
    | add a b x y => simp only [op_add _ _ (a.admissible _) (b.admissible _)]; exact add_mem x y
  · rw [← act_sub _ (h.1 j) (e.admissible j)]
    refine Factor.rk_le _ ((h.1 j).sub (e.admissible j)) (((near j).and size).mono fun i h => ?_)
    grw [h.1, h.2.trans (Nat.mul_le_mul_right _ C.le_succ)]; simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; exact le_of_eq (by field_simp)

end Setting
end RankTwoForms.Integers.Frobenius
