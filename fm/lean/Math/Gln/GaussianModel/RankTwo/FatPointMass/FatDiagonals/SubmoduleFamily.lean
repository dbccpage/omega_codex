import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.FibreSubmodule
import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.Defs
import Gln.GaussianModel.RankTwo.Multipliers.Tails.FatPoint

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Tails Filter Topology

variable {K : Ground} {O : Origin K} {B : Ball} {u : ℕ → ℕ} {X P : ℕ → Sys (Fun K.k)} {ε w : ℝ} {R : ℕ → Set Site}

def MovingFatPoint₂.pt (T : MovingFatPoint₂ O B u) (n : ℕ) : Pt K.S.V.const K.S.V.field := (T.probe n).pt (T.mass_pos n)

theorem MovingFatPoint₂.tight (T : MovingFatPoint₂ O B u) (n) : (T.pt n).Tight := fun _ => (T.probe n).value_le

namespace Diagonals

theorem exists_split (e : 0 < ε) (C : ℝ) (c : 0 < C := by positivity) : ∃ δ, C * δ = ε ∧ 0 < δ := ⟨ε / C, by field_simp, by positivity⟩

variable (O B u) in
def terms : Filter (MovingFatPoint₂ O B u × ℕ) := (fatPointFilter O B u).curry (hyperfilter ℕ)

theorem terms_fst {P : MovingFatPoint₂ O B u → Prop} (h : ∀ᶠ T in fatPointFilter O B u, P T) : ∀ᶠ x in terms O B u, P x.1 := eventually_curry_iff.2 (h.mono fun _ h => .of_forall fun _ => h)
theorem terms_snd {P : ℕ → Prop} (h : ∀ᶠ n in hyperfilter ℕ, P n) : ∀ᶠ x in terms O B u, P x.2 := eventually_curry_iff.2 (.of_forall fun _ => h)

theorem terms_off (c : ∀ n, (R n).Countable) : ∀ᶠ x in terms O B u, Disjoint (x.1.pt x.2).sites (R x.2) := (terms_fst (fatPointFilter_off c)).mono fun _ h => h _

variable (u) in
def Plain (X : ℕ → Sys (Fun K.k)) : Prop := ∃ L P, (K.scaled u).Line L ∧ IsBoundedRankRational u P ∧ L * P = X

theorem Plain.line (x : (K.scaled u).Line X) : Plain u X := ⟨X, 1, x, .one, mul_one _⟩
theorem Plain.plain_of_isBoundedRankRational (x : IsBoundedRankRational u X) : Plain u X := ⟨1, X, .one, x, one_mul _⟩
theorem Plain.one : Plain (K := K) u 1 := .line .one

theorem Plain.mul : Plain u X → Plain u P → Plain u (X * P) := fun ⟨_, _, a, b, e⟩ ⟨_, _, c, d, f⟩ =>
  ⟨_, _, a.mul c, b.mul d, by rw [mul_mul_mul_comm, e, f]⟩

theorem Plain.serves : Plain u X → ∀ᶠ T in fatPointFilter O B u, T.Serves X := fun ⟨_, _, a, b, e⟩ => e ▸ fatPointFilter_serves a b

theorem Plain.gen (x : Plain u X) (e : 0 < ε) : ∀ᶠ x in terms O B u, (x.1.pt x.2).Gen ε (X x.2) := eventually_curry_iff.2 <| x.serves.mono fun _ x => by
  filter_upwards [x.rational.over, x.eventually_excess_value e] with n o h using ⟨o, h _ _ _⟩

variable (O B u) in
structure Submod where
  S : ℕ → Set Site
  Z : MovingFatPoint₂ O B u → ℕ → (Fun K.k).Sub Unit
  countable (n) : (S n).Countable
  holds : ∀ᶠ T in fatPointFilter O B u, ∀ n, (T.pt n).Holds (S n) (Z T n)
  preserves : ∀ {X ε}, Plain u X → 0 < ε → ∀ᶠ x in terms O B u, (x.1.pt x.2).Preserves ε (S x.2) (Z x.1 x.2) (X x.2)

namespace Submod

@[simps] def tensor (Y : ℕ → (Fun K.k).Sub Unit) (c : ∀ n, (R n).Countable) (f : ∀ n, K.S.V.field (Y n)) (o : ∀ n, On (R n) (Y n)) : Submod O B u where
  S := R
  Z T n := (T.pt n).part ⊓ Y n
  countable := c
  holds := .of_forall fun T n => ⟨c n, by have := o n; apart, Class.inf _ (K.S.V.le (T.pt n).part_mem) (f n), inf_le_left⟩
  preserves x e := by
    replace e := exists_split e 2; obtain ⟨ε, rfl, e⟩ := e
    filter_upwards [x.gen e, terms_off c] with ⟨T, n⟩ g _ M A b eq t _ _ _
    dsimp only at *
    rw [← eq] at g
    have := o n
    refine (excess_tensor_le (a := Y n) (X := (T.pt n).part ⊓ M) (D := (T.pt n).value M A ⊔ (T.pt n).part ⊓ b) (by apart) (by apart) (inf_right_comm ..).le ?_).trans
      ((mul_le_of_le_one_left (exc_nonneg ..) (rk_le_one _)).trans (g.spans g.source t.mem le_rfl t.le t.span))
    rw [Indep.sup_inf (by apart) (by apart)]; order

@[simps] def sup (M N : Submod O B u) : Submod O B u where
  S n := M.S n ∪ N.S n
  Z T n := M.Z T n ⊔ N.Z T n
  countable n := (M.countable n).union (N.countable n)
  holds := by filter_upwards [M.holds, N.holds] with T a b n using (a n).sup (b n)
  preserves x e := by
    filter_upwards [terms_fst M.holds, terms_fst N.holds, M.preserves x (half_pos e), N.preserves x (half_pos e)] with _ a b c d
    simpa using c.sup d (a _) (b _)

structure Move (S R : ℕ → Set Site) where
  countable (n) : (S n).Countable
  g : ℕ → Perm Site
  off (n) : Disjoint (S n ∪ R n) (g n '' S n)
  fix (n) : ∀ s ∉ S n ∪ g n '' S n, g n s = s

theorem exists_move (M : Submod O B u) (c : ∀ n, (R n).Countable) : Nonempty (Move M.S R) := by
  have (n : ℕ) : ∃ g : Perm Site, Disjoint (M.S n ∪ R n) (g '' M.S n) ∧ ∀ s ∉ M.S n ∪ g '' M.S n, g s = s := by
    classical
    obtain ⟨g, d⟩ := Site.exists_disjoint (M.countable n) ((M.countable n).union (c n))
    have off (s) (m : s ∈ M.S n) : g s ∉ M.S n := fun h => Set.disjoint_left.1 d (.inl h) ⟨s, m, rfl⟩
    let f (s) := if s ∈ M.S n then g s else if g.symm s ∈ M.S n then g.symm s else s
    have e : f '' M.S n = g '' M.S n := Set.image_congr fun s m => ite_eq_left m
    refine ⟨Function.Involutive.toPerm f fun s => by grind, (e ▸ d : Disjoint _ (f '' _)), fun s (m : s ∉ _ ∪ f '' _) => show f s = s from ?_⟩
    rw [e] at m; simp only [Set.mem_union, Set.mem_image_equiv] at m; grind
  choose g a b using this
  exact ⟨M.countable, g, a, b⟩

theorem Move.fixes {S} (m : Move S R) : ∀ᶠ T in fatPointFilter O B u, ∀ n, ∀ s ∈ (T.pt n).sites, m.g n s = s :=
  (fatPointFilter_off fun n => (m.countable n).union ((m.countable n).image (m.g n))).mono fun _ d n s h => m.fix n s (Set.disjoint_left.1 (d n) h)

@[simps] def copy {S} (M : Submod O B u) (m : Move S R) : Submod O B u where
  S n := m.g n '' M.S n
  Z T n := perm (m.g n) (M.Z T n)
  countable n := (M.countable n).image _
  holds := by filter_upwards [M.holds, m.fixes] with T a b n using (a n).copy (b n)
  preserves x e := by filter_upwards [M.preserves x e, x.gen e, terms_fst m.fixes] with _ a b c using a.copy b.1 (c _)

variable (d : ℕ → Factor K.S.V.const K.S.V.field)

variable (O B u) in
structure Fibre where
  S : ℕ → Set Site
  Z : MovingFatPoint₂ O B u → ℕ → (Fun K.k).Sub Unit
  countable (n) : (S n).Countable
  plain : Plain u fun n => sys (d n).N (d n).A
  size (n) : exc (d n).N (d n).A ≤ 2 * rk (d n).g
  fits : ∀ᶠ T in fatPointFilter O B u, ∀ n, (d n).Fits (T.pt n) (S n) (Z T n)
  stable : ∀ {X ε}, Plain u X → 0 < ε → ∀ᶠ x in terms O B u, letI p := x.1.pt x.2; letI d := d x.2; letI U := (p.sites ∪ (d.T ∪ d.c.new ∪ S x.2))ᶜ
    ∀ ⦃M A b⦄, sys M A = X x.2 → Basis K.S.V.const b M A → On U M → On U A → On U b →
      exc (Z x.1 x.2 ⊓ M) (p.value (d.N ⊓ M) (d.A ⊔ A) ⊔ Z x.1 x.2 ⊓ b) ≤ ε * 2 * rk d.g * (p.mass * exc M A)

variable {d}

theorem Fibre.eventually_excess_le_fibre (V : Fibre O B u d) (x : Plain u X) (e : 0 < ε) : ∀ᶠ x in terms O B u, letI p := x.1.pt x.2; letI d := d x.2
    letI U := (p.sites ∪ (d.T ∪ d.c.new ∪ V.S x.2))ᶜ; ∀ ⦃M A b⦄, sys M A = X x.2 → Basis K.S.V.const b M A → On U M → On U A → On U b →
      exc (d.c.down (p.value (d.N ⊓ M) (d.A ⊔ A) ⊔ V.Z x.1 x.2 ⊓ M)) (p.value M A ⊔ d.pull p (V.Z x.1 x.2) ⊓ b) ≤ ε * (p.mass * exc M A) := by
  replace e := exists_split e (2 + 3 * 2); obtain ⟨ε, rfl, e⟩ := e
  filter_upwards [terms_fst V.fits, V.stable x e, x.gen e, V.plain.gen e, (V.plain.mul x).gen e] with _ f s g₁ g₂ g₃ M A b eq t m a o
  exact (f _).excess_value_sup_pull_le (eq ▸ g₁) g₂ (eq ▸ g₃) t (V.size _) (s eq t m a o) m a o

@[simps] def Fibre.pull (V : Fibre O B u d) : Submod O B u where
  S n := (d n).T ∪ (d n).c.new ∪ V.S n
  Z T n := (d n).pull (T.pt n) (V.Z T n)
  countable n := (d n).countable_sites.union (V.countable n)
  holds := V.fits.mono fun _ h n => (h n).holds
  preserves x e := by
    filter_upwards [terms_fst V.fits, V.eventually_excess_le_fibre x e, x.gen e] with ⟨T, n⟩ f h g M A b eq t m a o
    refine (excess_mono₃ ?_ le_rfl).trans (h eq t m a o)
    dsimp only at *
    have ⟨_, _, _, _⟩ := (d n).facts
    have ⟨_, _, _, _, _, _⟩ := f n
    rw [← eq] at g
    rw [Factor.pull, ← Factor.down_inf _ (by sites), Indep.sup_inf (by apart) (by apart)]
    exact (d n).c.down_mono (sup_le_sup_right ((T.pt n).value_le (d n).mem_N (d n).mem_A g.source g.kernel le_rfl) _)

@[simps] def fibre (M : Submod O B u) (p : Plain u fun n => sys (d n).N (d n).A) (top : ∀ n, (d n).N = ⊤ ∧ rk (d n).g = 1 / 2)
    (off : ∀ n, Disjoint (M.S n) (d n).c.new) : Fibre O B u d where
  S n := M.S n \ (d n).T
  Z := M.Z
  countable n := (M.countable n).mono Set.sdiff_subset
  plain := p
  size n := by linarith [(top n).2, excess_le_rk₂ (d n).N (d n).A, rk_le_one (d n).N]
  fits := by
    filter_upwards [M.holds, fatPointFilter_off fun n => (d n).countable_sites] with T h o n
    have : Disjoint (T.pt n).sites ((d n).T ∪ (d n).c.new) := o n
    exact ⟨T.tight n, (M.countable n).mono Set.sdiff_subset, by sites [off n], by sites [(h n).on], (h n).mem, by simpa [(top n).1] using (h n).le⟩
  stable x e := by
    filter_upwards [M.preserves x e, x.gen e] with ⟨T, n⟩ h g N A b eq t _ _ _
    dsimp only at *
    rw [← eq] at g
    rw [(top n).1, (top n).2, top_inf_eq]
    refine (excess_mono₃ le_rfl (sup_le_sup_right ?_ _)).trans ((h eq t (by sites) (by sites) (by sites)).trans_eq (by ring))
    exact (T.pt n).value_mono g.source g.kernel g.source (Class.sup _ (d n).mem_A g.kernel) (by sites) (by sites) le_rfl (by order)

@[simps] def sections (C : ℕ → (Fun K.k).Sub Unit) (p : Plain u fun n => sys (d n).N (d n).A) (t : ∀ n, rk (d n).g = exc (d n).N (d n).A) (c : ∀ n, (R n).Countable)
    (h : ∀ n, K.S.V.const (C n) ∧ C n ≤ (d n).N ∧ On ((d n).T ∪ R n) (C n) ∧ Disjoint (R n) ((d n).T ∪ (d n).c.new)) : Fibre O B u d where
  S := R
  Z T n := (T.pt n).part ⊓ C n
  countable := c
  plain := p
  size n := by linarith [t n, (d n).pos]
  fits := by
    filter_upwards [fatPointFilter_off fun n => (d n).countable_sites] with T o n
    have : Disjoint (T.pt n).sites ((d n).T ∪ (d n).c.new) := o n
    have ⟨m, l, _, _⟩ := h n
    exact ⟨T.tight n, c n, by sites, by apart, K.S.V.le (Class.inf _ (T.pt n).part_mem m), inf_le_inf_left _ l⟩
  stable x e := by
    filter_upwards [(p.mul x).gen e, x.gen e, terms_fst (fatPointFilter_off fun n => (d n).countable.union (c n))] with ⟨T, n⟩ g g' o N A b eq s _ _ _
    have : Disjoint (T.pt n).sites ((d n).T ∪ R n) := o n
    have ⟨m, l, _, _⟩ := h n
    have ⟨_, _, _, _⟩ := (d n).facts
    dsimp only [Pi.mul_apply] at *
    rw [← eq] at g g'
    rw [Cut.sys_mul (by sites)] at g
    rw [inf_assoc, inf_assoc]
    refine (g.spans (Class.inf _ m g'.source) (Class.inf _ m s.mem) (inf_le_inf_right _ l) (inf_le_inf l s.le) ((inf_le_inf_left _ s.span).trans ?_)).trans_eq ?_
    · rw [Indep.inf_sup (by sites) (by sites)]; order
    · rw [Cut.excess_inf_sup_of_indep (by sites), t]; ring

end Submod
end Diagonals
end RankTwoForms
