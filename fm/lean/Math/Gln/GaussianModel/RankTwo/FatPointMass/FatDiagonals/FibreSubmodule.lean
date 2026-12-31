import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.GenericQuotient

noncomputable section
namespace RankTwoForms.Diagonals
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Tails

variable {Ω : Lin} [Tensor Ω] (k F : SubField Ω) {M B R X Y Z E V b : Ω.Sub Unit} {S : Set Site} {ε δ μ w : ℝ}

structure Factor where
  T : Set Site
  countable : T.Countable
  (N A g : Ω.Sub Unit)
  c : Cancel T ⊥ g
  on_N : On T N
  on_A : On T A
  mem_N : k N
  mem_A : F A
  mem_g : k g
  mem_c : c.In k.toClass
  le : g ≤ N
  pos : 0 < exc N A

variable {k F}

theorem exists_factor [Complete Ω] (r : k.Rich) {N A g : Ω.Sub Unit} (x : (sys N A).Over k F) (m : k g) (l : g ≤ N) (pos : 0 < rk g) (s : S.Countable)
    (n : On Sᶜ N) (a : On Sᶜ A) (o : On Sᶜ g) : ∃ d : Factor k F, Disjoint S (d.T ∪ d.c.new) ∧ d.N = N ∧ d.A = A ∧ d.g = g := by
  obtain ⟨T, t, n', a', o'⟩ := Site.exists_large ((eventually_on N).and ((eventually_on A).and (eventually_on g)))
  have t' : (T ∩ Sᶜ).Countable := t.mono Set.inter_subset_left
  obtain ⟨c, i, _⟩ := r.exists_cancel (E' := ⊥) (Class.bot _) m (bot_lt_iff_ne_bot.2 fun e => by simp [e, rk_bot] at pos) t' (Class.bot _) (On.inter o' o) s
  have ⟨u, v, w⟩ := Sys.over_sys.1 x
  exact ⟨⟨_, t', N, A, g, c, On.inter n' n, On.inter a' a, u, v, m, i, l, w⟩, by dsimp only; sites, rfl, rfl, rfl⟩

namespace Factor
variable (d : Factor k F) (p : Pt k F)

abbrev sites : Set Site := d.T ∪ d.c.new

theorem countable_sites : d.sites.Countable := d.countable.union d.c.countable
theorem rk_pos : 0 < rk d.g := by simpa [rk_bot] using d.c.pos
theorem facts : On d.T d.N ∧ On d.T d.A ∧ On d.T d.g ∧ Disjoint d.T d.c.new := ⟨d.on_N, d.on_A, d.c.on_top, d.c.disjoint⟩

theorem rank_mul_excess_down (x : On d.c.newᶜ X) (y : On d.c.newᶜ Y) : rk d.g * exc (d.c.down X) (d.c.down Y) = exc (X ⊓ d.g) Y := by
  simp [d.c.excess_down x y, rk_bot, mul_div_cancel₀ _ d.rk_pos.ne']

theorem dist_down (x : On d.c.newᶜ X) (y : On d.c.newᶜ Y) : rk d.g * dist (d.c.down X) (d.c.down Y) ≤ dist X Y := by
  simpa [rk_bot, le_div_iff₀' d.rk_pos] using d.c.dist_down_le x y

theorem down_inf (y : On (d.T ∪ d.c.new)ᶜ Y) (X) : d.c.down (X ⊓ Y) = d.c.down X ⊓ Y := d.c.down_inf_off y (by simp)

theorem down_sup (x : On d.c.newᶜ X) (y : On (d.T ∪ d.c.new)ᶜ Y) : d.c.down (Y ⊓ d.g ⊔ X) = Y ⊔ d.c.down X := by
  have ⟨_, _, _, _⟩ := d.facts
  have := d.c.down_inf_source Y
  rw [d.c.down_sup (by sites) x (by simp)]
  simp_all [d.c.down_off y]

def pull (R : Ω.Sub Unit) : Ω.Sub Unit := d.c.down (p.value d.N d.A ⊔ R)

structure Fits (S : Set Site) (R : Ω.Sub Unit) : Prop where
  tight : p.Tight
  countable : S.Countable
  off : Disjoint (p.sites ∪ S) (d.T ∪ d.c.new)
  on : On (p.sites ∪ d.T ∪ S) R
  mem : F R
  le : R ≤ p.part ⊓ d.N

variable {d p}

theorem Fits.holds (h : d.Fits p S R) : p.Holds (d.sites ∪ S) (d.pull p R) := by
  have ⟨_, _, _, _⟩ := d.facts
  have ⟨t, s, _, _, m, l⟩ := h
  refine ⟨d.countable_sites.union s, d.c.on_down_of_subset (by apart) (by sites) (by sites),
    (d.mem_c.mono p.le).down (Class.bot _) (Class.sup _ (p.value_mem d.mem_N d.mem_A) m), ?_⟩
  exact (d.c.down_mono ((sup_le (t d.mem_N _) l).trans inf_le_left)).trans (d.c.down_off (by apart)).le

theorem Fits.value_le (h : d.Fits p S R) : p.value ⊤ ⊥ ≤ d.pull p R := by
  have ⟨_, _, _, _⟩ := d.facts
  have ⟨_, _, _, _, _, _⟩ := h
  rw [← d.c.down_off (Y := p.value ⊤ ⊥) (by apart), ← d.c.down_inf_source]
  exact d.c.down_mono (le_sup_of_le_left (by simpa using p.value_one_le d.mem_N d.mem_A d.le))

theorem Fits.excess_value_sup_pull_le (h : d.Fits p S R) (x : p.Gen ε (sys M B)) (y : p.Gen ε (sys d.N d.A)) (z : p.Gen ε (sys d.N d.A * sys M B)) (t : Basis k b M B)
    (size : exc d.N d.A ≤ w * rk d.g) (s : exc (R ⊓ M) (p.value (d.N ⊓ M) (d.A ⊔ B) ⊔ R ⊓ b) ≤ ε * w * rk d.g * (p.mass * exc M B))
    (m : On (p.sites ∪ (d.T ∪ d.c.new ∪ S))ᶜ M) (o : On (p.sites ∪ (d.T ∪ d.c.new ∪ S))ᶜ B) (o' : On (p.sites ∪ (d.T ∪ d.c.new ∪ S))ᶜ b) :
    exc (d.c.down (p.value (d.N ⊓ M) (d.A ⊔ B) ⊔ R ⊓ M)) (p.value M B ⊔ d.pull p R ⊓ b) ≤ (2 + 3 * w) * ε * (p.mass * exc M B) := by
  have ⟨_, _, _, _⟩ := d.facts
  have ⟨tight, c, _, on, mem, le⟩ := h
  have ov := Sys.over_sys.2 ⟨d.mem_N, d.mem_A, d.pos⟩
  have off : Disjoint p.sites d.T := by sites
  have inj := (z.mul d.countable off d.on_N d.on_A ov x.1).injective (E := p.part ⊓ d.g) (Pt.Gen.mul d.countable off d.on_N d.on_A ov (by rwa [mul_one]) .one)
    ⟨c, on, mem, le⟩ t.toTriv (inf_le_inf_left _ d.le) 
    (by rw [Pt.mul_sites]; apart) (by rw [Pt.mul_sites]; apart) (by rw [Pt.mul_sites]; apart) (by rw [Pt.mul_sites]; apart)
  simp only [Pt.mul_value, Pt.mul_mass, inf_top_eq, sup_bot_eq] at inj
  have span := x.spans x.source t.mem le_rfl t.le t.span
  have l₁ := p.value_le x.source x.kernel d.mem_N d.mem_A d.le
  have l₂ := p.value_le d.mem_N d.mem_A x.source x.kernel t.le
  have l₃ := tight (k.inf d.mem_N x.source) (d.A ⊔ B)
  rw [inf_comm M, sup_comm B] at l₁
  refine le_of_mul_le_mul_left ?_ d.rk_pos
  rw [pull, ← d.down_inf (by sites), ← d.down_sup (by apart) (by apart), d.rank_mul_excess_down (by apart) (by apart), Indep.sup_inf (Q := b) (by apart) (by apart)]
  rw [← exc_inf_inf_of_indep (by apart) (by apart), Indep.sup_inf (by apart) (by apart)] at inj
  replace span := mul_le_mul_of_nonneg_left span (rk_nonneg d.g)
  rw [← exc_inf_inf_of_indep (by apart) (by apart), Indep.sup_inf (by apart) (by apart)] at span
  generalize p.value (d.N ⊓ M) (d.A ⊔ B) = V at *
  generalize p.value M B ⊓ d.g = U at *
  generalize p.value d.N d.A ⊓ b = W at *
  have a : exc ((V ⊔ R ⊓ M) ⊓ d.g) (U ⊔ p.part ⊓ d.g ⊓ b ⊓ (V ⊔ R ⊓ b)) ≤ _ := (excess_mono₃ (by order)
    (by rw [sup_inf_assoc_of_le _ (by order)]; order)).trans (excess_inf_inf (p.part ⊓ M ⊓ d.g) (V ⊔ R ⊓ b ⊔ R ⊓ M) (U ⊔ p.part ⊓ b ⊓ d.g) (V ⊔ R ⊓ b))
  have c := excess_triangle₄ ((V ⊔ R ⊓ M) ⊓ d.g) (U ⊔ p.part ⊓ d.g ⊓ b ⊓ (V ⊔ R ⊓ b)) (U ⊔ (W ⊔ R ⊓ b))
  have e := excess_sup_sup U (p.part ⊓ d.g ⊓ b ⊓ (V ⊔ R ⊓ b)) U (W ⊔ R ⊓ b)
  rw [excess_sup_self₅] at a
  rw [excess_self₃, excess_eq_rank_sub_rank_inf₂ (_ ⊓ _), inf_assoc _ (V ⊔ _), inf_of_le_right (sup_le_sup_right l₂ _)] at e
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂ (_ ⊓ b)] at inj
  linarith [mul_le_mul_of_nonneg_left size (mul_nonneg x.nonneg (mul_pos p.mass_pos x.pos).le)]

theorem Fits.dist_divide (h : d.Fits p S R) (z : p.Holds S Z) (s : p.Preserves ε S Z (sys d.N d.A)) (t : Basis k d.g d.N d.A) (pos : 0 < μ) :
    dist (Z ⊔ d.pull p R) (d.pull (z.divide pos) R) ≤ ε * p.mass := by
  have ⟨_, _, _, _⟩ := d.facts
  have ⟨_, _, _, _, _, _⟩ := h
  have := z.on
  refine le_of_mul_le_mul_left ?_ d.rk_pos
  rw [pull, pull, ← d.down_sup (by apart) (by apart), Pt.Holds.divide_value]
  refine (d.dist_down (by apart) (by apart)).trans ?_
  have := d.le
  have s := s rfl t (by sites) (by sites) (by sites)
  rw [← t.rk] at s
  rw [dist_eq_excess_add_excess, excess_eq_zero₂.2 (by order), zero_add]
  exact (excess_mono₃ (by order) (by order)).trans ((excess_sup_right_le _ _ (p.value d.N d.A ⊔ R)).trans (s.trans_eq (by ring)))

theorem dist_value (tight : p.Tight) (x : p.Gen ε (sys d.N d.A)) (y : p.Gen ε (sys ⊤ Y)) (z : p.Gen ε (sys d.N d.A * sys ⊤ Y)) (t : Basis k d.g d.N d.A)
    (m : k X) (l : X ≤ d.N) (off : Disjoint p.sites (d.T ∪ d.c.new)) (o : On (p.sites ∪ d.c.new)ᶜ X) (o' : On (p.sites ∪ (d.T ∪ d.c.new))ᶜ Y)
    (near : exc X (d.A ⊔ Y) + exc (d.N ⊓ Y) (d.A ⊔ X) ≤ δ * exc d.N d.A) : dist (d.pull p (p.part ⊓ X)) (p.value ⊤ Y) ≤ (2 * δ + 7 * ε) * p.mass := by
  have ⟨_, _, _, _⟩ := d.facts
  rw [Cut.sys_mul (by sites), inf_top_eq] at z
  have rank : exc d.N (d.A ⊔ Y) = exc d.N d.A * exc ⊤ Y := by rw [← Cut.excess_inf_sup_of_indep (by sites), inf_top_eq]
  have rank' : exc d.g (d.A ⊔ Y) = exc d.N d.A * exc ⊤ Y := by rw [← t.rk, ← t.eq, ← Cut.excess_inf_sup_of_indep (by sites), inf_top_eq]
  have l₁ := p.value_mono d.mem_N d.mem_A d.mem_N z.kernel (by sites) (by sites) le_rfl (by order)
  have l₂ := p.value_le y.source y.kernel d.mem_N d.mem_A d.le
  rw [top_inf_eq, sup_comm] at l₂
  have a := d.dist_down (X := p.value d.N d.A ⊔ p.part ⊓ X) (Y := p.value d.N (d.A ⊔ Y)) (by apart) (by apart)
  have b := d.dist_down (X := p.value ⊤ Y ⊓ d.g) (Y := p.value d.N (d.A ⊔ Y) ⊓ d.g) (by apart) (by apart)
  have e (X : Ω.Sub Unit) : d.c.down (X ⊓ d.g) = d.c.down X := by simpa using d.c.down_inf_source X
  rw [e, e, d.c.down_off (by apart), dist_comm, dist_of_le (le_inf l₂ inf_le_right), Indep.rk_inf (R := p.value ⊤ Y) (by apart)] at b
  have c := mul_le_mul_of_nonneg_left (dist_triangle (d.pull p (p.part ⊓ X)) (d.c.down (p.value d.N (d.A ⊔ Y))) (p.value ⊤ Y)) (rk_nonneg d.g)
  have s := excess_sup_le₂ (p.value d.N d.A) (p.part ⊓ X) (p.value d.N (d.A ⊔ Y))
  rw [excess_eq_zero₂.2 l₁] at s
  have b₁ := (z.bounds m l).1
  have b₂ := (z.bounds d.mem_N le_rfl).2
  have b₃ := x.excess_le_of_constant_le d.mem_N m le_rfl l
  have b₄ := (z.bounds d.mem_g d.le).2
  have b₅ := (y.bounds k.top le_rfl).1
  have u := tight d.mem_N (d.A ⊔ Y)
  rw [excess_of_ge₂ u] at b₂
  rw [excess_of_ge₂ (sup_le (tight d.mem_N _) (inf_le_inf_left _ l))] at b₃
  rw [excess_eq_rank_sub_rank_inf₂ (_ ⊓ _), show p.part ⊓ d.g ⊓ p.value d.N (d.A ⊔ Y) = p.value d.N (d.A ⊔ Y) ⊓ d.g by order, Indep.rk_inf (by apart), rank'] at b₄
  rw [excess_of_ge₂ (tight k.top _), inf_top_eq] at b₅
  rw [dist_eq_two_mul_excess (_ ⊔ _)] at a
  have f := excess_le_excess_sup_add₂ d.N (d.N ⊓ Y) (d.A ⊔ X)
  have g : exc d.N (d.A ⊔ X ⊔ d.N ⊓ Y) ≤ exc d.N (d.A ⊔ Y) := by
    have := Degree.kernel_mul d.on_N d.on_A (Class.top _) (by sites : On d.Tᶜ Y)
    simp only [excess_eq_rank_sub_rank_inf₂]; gcongr _ - rk ?_
    rw [inf_top_eq] at this; order
  have one : exc ⊤ Y ≤ 1 := (excess_le_rk₂ ..).trans (rk_le_one _)
  refine le_of_mul_le_mul_left ?_ d.pos
  simp only [t.rk, rank, pull] at *
  have := p.mass_pos; have := d.pos; have := x.nonneg
  linear_combination c + a + b + 2 * s + 2 * b₁ + b₂ + b₃ + b₄ + exc d.N d.A * b₅ + p.mass * (f + g + 2 * near + exc_nonneg (d.N ⊓ Y) (d.A ⊔ X)) +
    5 * ε * p.mass * exc d.N d.A * one

end Factor
end RankTwoForms.Diagonals
