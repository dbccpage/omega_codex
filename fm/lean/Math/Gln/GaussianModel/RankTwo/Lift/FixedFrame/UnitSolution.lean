import Gln.GaussianModel.RankTwo.Lift.FixedFrame.FrameModel
import Gln.GaussianModel.RankTwo.Lift.FixedFrame.UnitMultiplier
import Gln.GaussianModel.RankTwo.Lift.BoundedHeight.FrameCopies
import Gln.GaussianModel.RankTwo.Lift.BoundedHeight.VanishingSections
import Gln.GaussianModel.RankTwo.Heights.Frames.GeneralSections

set_option maxHeartbeats 1000000
noncomputable section
namespace RankTwoForms.Lift.Fixed.Window
open GaussianFoundations hiding Apart
open GaussianFoundations.Galois Maass ValuedField Heights

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}
  {Λ Θ θ₀ e σ : ℝ} (𝒲 : Window 𝓛 Λ Θ θ₀ e) {U : Set Site}

structure IsHalf (σ : ℝ) (i : Bool) (P V Q : Form 𝓛) (c : Cheap 𝓛) (T : Set Site) : Prop where
  model : ∃ c, 𝒲.IsModel 1 (halfFrameDegree σ i) c P
  cut : 𝒲.IsCut i (σ ^ 3)⁻¹ (2 - 2 * σ) V Q
  disjoint : Disjoint P.sites Q.sites
  fits : c.Fits (P * Q) T (𝒲.M ^ 36)
  misses : c.N ⊓ c.Z = ⊥
  likely : 𝓛.Likely (3 / 𝒲.M) fun u => ∀ 𝒦, 𝒲.At u 𝒦 → IsUnitOf (P.space u * Q.space u) 𝓛.Q.w Θ (6 * σ) (c.at u) ∧
    (P.space u * V.space u).part 𝓛.Q.w Θ (c.at u) ≤ 2 * (e * Θ)

theorem inside {i A w V Q} (h : 𝒲.IsCut i A w V Q) (u) : Inside (Q.space u) (V.space u) :=
  ⟨⟨h.valid.space u, Space.ext rfl rfl (funext (h.const u).kernel) (by simpa [h.valid.lat] using (h.const u).rank)⟩, h.built.valid.space u, h.subset,
    (𝓛.emb u).mono h.le⟩

theorem cut {i A w V Q u 𝒦} (h : 𝒲.IsCut i A w V Q) (k : 𝒲.At u 𝒦) : ∃ G : 𝒦.Cut i A w, G.V = V.amb u ∧ G.Q = Q.amb u := by
  obtain ⟨𝒦₀, g, e⟩ := 𝒲.good k
  rw [e]
  exact h.cut g

variable (s : SmallErrorBounds σ Λ e) (v : U.Countable)
include s v

theorem exists_half (i) : ∃ P V Q c T, 𝒲.IsHalf σ i P V Q c T ∧ Disjoint U ((P * Q).sites ∪ T) := by
  obtain ⟨⟨_, _, _, _, _, _, _⟩, _, _, _, _, _, _, _, _⟩ := And.intro 𝒲.numbers s
  obtain ⟨P, p, _⟩ := 𝒲.exists_isModel (g := 1) (a := halfFrameDegree σ i) (c := fun k => if k = i then 2 - 2 * σ else 0) (by simp) (by grind [halfFrameDegree]) v
  have _ := p.is
  obtain ⟨V, Q, q, _⟩ := 𝒲.exists_cut (A := (σ ^ 3)⁻¹) (w := 2 - 2 * σ) i (by grind) (by linarith) (v.union p.is.1.countable)
  have ⟨⟨_, m, _, _⟩, n, _, _, _, _, _, _⟩ := q
  have f : (P * Q).Valid := by valid
  obtain ⟨T, _, _, -, ⟨c, b, rfl⟩, h⟩ := 𝒲.exists_solves (F := P * V) (n := 6) (θ := Θ) (by valid) f
    (by simpa [n, p.gen] using p.made.mul m (by simp [n])) (by simp [n, p.gen]) (f.isNeutralQuotientLattice_const 𝒲.M_pos.le) (bot_lattice_family_small 𝒲.M_pos.le) (inf_le_inf_left _ q.le)
    (mul_le_mul_of_nonneg_left q.rank p.is.1.rank_pos.le) le_rfl (v.union f.countable) (by grind)
  obtain ⟨T', Γ, -, _, b', z, g⟩ := 𝒲.exists_sample b f v le_rfl
  refine ⟨P, V, Q, _, _, ⟨⟨_, p⟩, q, by sites, b', z, h.mono fun u h 𝒦 k => ?_⟩, by sites⟩
  obtain ⟨𝒦₀, good, e₀⟩ := 𝒲.good k
  obtain ⟨G, eV, eQ⟩ := 𝒲.cut q k
  have fine := 𝒲.fine k
  have l := (p.splits k i).late
  have _ : (P.amb u).size ≤ 11 := by
    simp only [Amb.size_eq, Amb.tot_def, Form.amb_deg, Form.amb_count, p.count]; grind [p.deg true, p.deg false, halfFrameDegree]
  have fr : 𝒦.Frame (P.amb u * V.amb u) := eV ▸ (l.mul G.plain (by simp [G.gen, p.gen]) (by rw [eV]; sites)).frame (by degs [G.size_le, fine.numbers])
  replace h : 𝒦.Solves (P.amb u) G.V G.Q Θ (P.amb u).source ⊥ (c.at u) := by
    rw [eV, eQ, e₀]
    exact h 𝒦₀ good (by rw [e₀] at fr; exact ⟨fr.1, fr.2⟩) rfl rfl rfl
  have _ : 0 < Θ := by linarith
  have _ := 𝒦.η_pos
  have η : Λ ^ 2 * 𝒦.η ≤ e * Θ := by grw [← show θ₀ ≤ Θ by linarith, ← fine.small, ← 𝒦.error_mono (k := 2) (by norm_num), show Λ ≤ 𝒦.H by linarith [fine.numbers]]
  have η' := (le_mul_of_one_le_left 𝒦.η_pos.le (one_le_pow₀ (n := 2) ‹1 ≤ Λ›)).trans η
  have h₀ : (P.amb u * G.V).share 𝒦.w Θ (c.at u) ≤ 𝒦.η := by simpa using h.share_le (eV ▸ fr.valid) bot_le
  have h₁ {J} := G.balanced (J := J) (θ := Θ) fine s (by simpa using ‹0 < e›.le) (by simpa using p.splits k i) (by simp [p.gen]) (by simp [p.count])
    (fun k => by rw [Form.amb_deg]; grind [p.deg k]) (by rw [eQ]; sites) ⟨by linarith, le_rfl⟩ h.le h₀ η (by simpa only [bot_sup_eq] using h.complete.trans η')
  rw [eQ, fine.w, ← Form.form_ambient_mul] at h₁
  obtain ⟨r, g, general⟩ := g u
  have x : c.at u ≤ ((P * Q).amb u).source := b.at_le f u
  have y := b'.at_le f u
  have a := f.amb_is_space u
  rw [Form.space_mul] at a
  refine ⟨⟨a.3 ▸ y, r.trans (min_eq_left ?_), ?_⟩, ?_⟩
  · have h := h₁ (twist_le_self ‹0 < Θ›.le (c.at u)) ⟨Θ, le_rfl⟩
    have _ := f.rank_pos
    have _ := (f.amb u).rank_pos
    have w := (𝒲.unit_mem (g := ((P * Q).amb u).gen) k (by simp [n, p.gen])).2
    have _ := rk_nonneg (span (c.at u))
    grw [Amb.share_eq_zero _ ((twist Θ).mono x), Kit.Data.length, ← w, len_le_mul_rk ‹0 < Θ›.le le_rfl, ← show (σ ^ 3)⁻¹ ≤ Λ by linarith, Form.amb_rank,
      mul_zero, add_zero] at h
    field_simp at h
    nlinarith only [h, rk_nonneg (span (c.at u)), ‹σ ≤ 1 / 99›, f.rank_pos]
  · have h := h₁ le_rfl (by within)
    rw [𝒦.length_of_le _ le_rfl, zero_add, mul_le_mul_iff_right₀ (by positivity)] at h
    refine le_trans ?_ (a.share ..).le
    change _ ≤ Amb.share _ _ _ (c.d u (neutralLat 𝓛 Γ))
    linarith [g _ Huge.w_mem Θ (by grind), show 𝒦.η = 𝒲.η by rw [e₀], mul_le_mul_of_nonneg_right ‹99 * e ≤ σ› ‹0 < Θ›.le]
  · rw [← ((p.is.1.amb_is_space u).mul (q.built.1.amb_is_space u)).share]
    rw [eV, fine.w] at h₀
    refine ((P.amb u * V.amb u).share_le_share _ Θ (general 𝒦₀ good).le fr.valid (x.trans ?_)).trans (by linarith)
    rw [a.3, ((p.is.1.amb_is_space u).mul (q.built.1.amb_is_space u)).3]
    exact Space.lat_mono (P.space u) (𝒲.inside q u).le

structure IsBridge (σ : ℝ) (M F P Q : Form 𝓛) (c : Cheap 𝓛) (T : Set Site) (R : E.Sub Unit) (u : MainLog) : Prop where
  const : (Q.space u).IsConst
  unit : IsUnitOf ((P * Q).space u) 𝓛.Q.w Θ (2 * (6 * σ)) (c.at u)
  len_le {Γ Z} : On ((M * (F * P) * Q).sites ∪ T)ᶜ Γ → On ((F * Q).sites ∪ T)ᶜ Z →
    len (c.at u ⊓ sub ((M * F).space u).source ⊓ sub Γ) (sub (𝓛.emb u R ⊓ Γ ⊔ Z) ⊔ ball Θ) ≤
      (F * Q).rank * (99 * σ * Θ * 𝒲.κ 3 * (M * P).rank * rk Γ + len (lat (((M * P).space u).source ⊓ Γ)) (sub Z ⊔ ball Θ))

def both (σ : ℝ) : Kind E := ⟨𝒲.base 1 * 𝒲.O ^ 4, 𝒲.pair (halfFrameDegree σ true)⟩ * ⟨𝒲.base 1 * 𝒲.O ^ 4, 𝒲.pair (halfFrameDegree σ false)⟩

theorem exists_bridge {M : Form 𝓛} {F : Bool → Form 𝓛} (m : 𝒲.IsModel 3 0 0 M) (f : ∀ i, 𝒲.Tamed 1 (halfFrameDegree σ i) (F i))
    (_ : Disjoint (F true).sites (F false).sites) (_ : Disjoint M.sites (F true * F false).sites) (_ : (M * (F true * F false)).sites ⊆ U) :
    ∃ (P Q : Form 𝓛) (c : Cheap 𝓛) (T : Set Site), P.Is (𝒲.both σ).D (𝒲.both σ).s ∧ Q.Valid ∧ Q.sys = 1 ∧ Disjoint P.sites Q.sites ∧
      Disjoint U ((P * Q).sites ∪ T) ∧ c.Fits (P * Q) T (𝒲.M ^ 36 + 𝒲.M ^ 36) ∧ c.N ⊓ c.Z = ⊥ ∧ Made 𝒲.H 𝒲.base 𝒲.rod 3 15 (M * P).sys ∧
      ((M * P).gen = 3 ∧ (M * P).count = 15 ∧ ∀ i, (M * P).deg i ∈ Set.Icc 2 (2 + 3 * e)) ∧ 𝓛.Likely (3 / 𝒲.M + 3 / 𝒲.M) fun u => ∀ 𝒦, 𝒲.At u 𝒦 →
        𝒦.Late ((M * P).amb u) ∧ ∀ R, ((M * (F true * F false * P)).space u).Tight 𝓛.Q.w (𝓛.emb u R) θ₀ e (16 * 𝒲.κ 3) →
          𝒦.Linked θ₀ e 3 (𝒲.κ 3) (fun _ => 4) ((M * (F true * F false * P)).space u) → 𝒲.IsBridge σ M (F true * F false) P Q c T R u := by
  obtain ⟨⟨_, _, _, _, _, _, _⟩, _, _, _, _, _, _, _, _⟩ := And.intro 𝒲.numbers s
  have le (i k) : halfFrameDegree σ i k ≤ Λ := by grind [halfFrameDegree]
  obtain ⟨P, V, Q, c, T, ⟨⟨_, p⟩, q, _, b, z, h⟩, _⟩ := 𝒲.exists_half s v true
  have ⟨_, _, _, _, _⟩ := And.intro p.is (And.intro q.valid (And.intro m.is (And.intro (f true).1 (f false).1)))
  obtain ⟨P', V', Q', c', T', ⟨⟨_, p'⟩, q', _, b', z', h'⟩, _⟩ := 𝒲.exists_half (U := U ∪ ((P * Q).sites ∪ T)) s (v.union (.union (by valid) b.1)) false
  have ⟨_, _⟩ := And.intro p'.is q'.valid
  have deg (i) : (M * (P * P')).deg i ∈ Set.Icc 2 (2 + 3 * e) := by
    have := And.intro (m.deg i) (And.intro (p.deg i) (p'.deg i))
    simp only [Form.mul_deg, Pi.zero_apply] at this ⊢
    cases i <;> grind only [halfFrameDegree, Set.mem_Icc]
  have gen : (M * (P * P')).gen = 3 ∧ (M * (P * P')).count = 15 := by simp [m.gen, p.gen, p'.gen, m.count, p.count, p'.count]
  have fits := b.join (G := P * P' * (Q * Q')) b' (Class.inf _ b.neutral b'.neutral) ((inf_le_inf b.le b'.le).trans (inf_inf_inf_comm ..).le)
  refine ⟨P * P', Q * Q', _, _, p.is.mul p'.is, by valid, by simp [q.numbers, q'.numbers], by sites, by sites, fits,
    (Heights.inf_inf_sup (N := c.N) (N' := c'.N) (A := c.Z) (A' := c'.Z) (T := (P * Q).sites ∪ T) (by sites) (by sites) (by sites) (by sites)).trans (by simp [z, z']),
    by simpa [mul_assoc] using (m.made.mul p.made (by simp)).mul p'.made (by simp), ⟨gen.1, gen.2, deg⟩, (h.and h').mono fun u ⟨h, h'⟩ 𝒦 k => ?_⟩
  have late : 𝒦.Late ((M * (P * P')).amb u) := by
    rw [← mul_assoc]
    exact ((m.splits k true).late.mul (p.splits k true).late.plain (by simp [m.gen, p.gen]) (by sites)).mul (p'.splits k true).late.plain
      (by simp [m.gen, p'.gen]) (by sites)
  refine ⟨late, fun R r l => ?_⟩
  have fine := 𝒲.fine k
  have t : Θ ∈ Set.Icc θ₀ Θ := ⟨by linarith, le_rfl⟩
  have a : |2 - 2 * σ - (2 - 2 * σ)| ≤ e := by simpa using ‹0 < e›.le
  obtain ⟨⟨G, eV, eQ⟩, G', eV', eQ'⟩ := And.intro (𝒲.cut q k) (𝒲.cut q' k)
  have ins : ∀ i, Inside (cond i (Q.space u) (Q'.space u)) (cond i (V.space u) (V'.space u)) := Bool.rec (𝒲.inside q' u) (𝒲.inside q u)
  have eq : (c.join c' (c.N ⊓ c'.N)).at u = c.at u * c'.at u := by
    have := b.lies u
    change c'.d u (c.d u (neutralLat 𝓛 (c.N ⊓ c'.N))) = _
    rw [neutralLat_inf, mul_comm, (b.down u).mul (neutralLat 𝓛 c'.N) (neutralLat 𝓛 c.N), mul_comm]
    exact (b'.down u).mul (c.at u) (neutralLat 𝓛 c'.N)
  obtain ⟨x, x'⟩ := IsUnitOf.pair (F := (cond · (P.space u) (P'.space u))) (u := (cond · (c.at u) (c'.at u)))
    (T := (cond · ((P * Q).sites ∪ T) ((P' * Q').sites ∪ T'))) ins (by linarith) (by dsimp only [cond]; sites)
    (Bool.rec ⟨p'.is.1.space u, ‹_›, Set.subset_union_left, b'.lies u, h' 𝒦 k⟩ ⟨p.is.1.space u, ‹_›, Set.subset_union_left, b.lies u, h 𝒦 k⟩)
  have lies := fits.lies u
  replace x' := eq ▸ x'
  replace x := eq ▸ x
  have ⟨_, _⟩ := And.intro b.1 b'.1
  clear h h' z z' b b' eq
  refine ⟨by simpa using (𝒲.inside q u).1.times (𝒲.inside q' u).1, by simpa using x, fun {Γ Z} _ _ => ?_⟩
  generalize (c.join c' (c.N ⊓ c'.N)).at u = y at x x' lies
  clear fits
  obtain ⟨⟨A, _, _⟩, B, _, _⟩ := And.intro (exists_on Γ) (exists_on Z)
  have old (i) : 𝓛.Q.w.IsMeanExchangeable ((F i).space u).kernel := ((f i).1.values u).old (f i).1.field (by simp)
  obtain ⟨C, g, γ, _, _, g₁⟩ := exists_unit (T := U ∪ (P * Q * (P' * Q')).sites ∪ (T ∪ T') ∪ A ∪ B) fine s (by simp) (𝒲.unit_mem k (by simp)).1 t
    ((f true).linked k (le _)) (by valid) G a (eQ ▸ q.valid.amb_is_space u) (eV ▸ q.built.1.amb_is_space u) (𝒲.inside q u) (by sites) (by valid)
  obtain ⟨C', g', γ', _, _, g₂⟩ := exists_unit (T := U ∪ (P * Q * (P' * Q')).sites ∪ (T ∪ T') ∪ A ∪ B ∪ C.sites) fine s (by simp) (𝒲.unit_mem k (by simp)).1 t
    ((f false).linked k (le _)) (by valid) G' a (eQ' ▸ q'.valid.amb_is_space u) (eV' ▸ q'.built.1.amb_is_space u) (𝒲.inside q' u) (by sites) (by valid)
  obtain ⟨w, w'⟩ := IsUnitOf.pair (F := (cond · ((F true).space u * C) ((F false).space u * C'))) (u := (cond · g g'))
    (T := (cond · ((F true).space u * C * Q.space u).sites ((F false).space u * C' * Q'.space u).sites)) ins (by linarith) (by dsimp only [cond]; sites)
    (Bool.rec ⟨by dsimp only [cond]; valid, by dsimp only [cond]; sites, subset_rfl, ‹_›, g₂⟩
      ⟨by dsimp only [cond]; valid, by dsimp only [cond]; sites, subset_rfl, ‹_›, g₁⟩)
  simp only [Bool.cond_true, Bool.cond_false, mul_mul_mul_comm _ C] at w w'
  have _ := 𝒲.κ_pos (g := 3) (by simp)
  have bal : ((M * (P * P')).space u).toSample₂.BalancedAt 𝓛.Q.w Θ σ (4 * 𝒲.κ 3) := by
    have vol : 4 ≤ ((M * (P * P')).amb u).vol := by change _ ≤ (M * (P * P')).deg true * (M * (P * P')).deg false; nlinarith only [(deg true).1, (deg false).1]
    have _ := 𝒦.unit_pos 3
    have := fine.numbers
    refine ((fine.w ▸ ((by valid : (M * (P * P')).Valid).amb_is_space u).balancedAt (ξ := e) (μ := 4 * 𝒦.unit 3) (θ := Θ) ⟨late, ?_⟩ (by grind) ?_ (by positivity)
      (by rw [Form.amb_gen, gen.1]; gcongr)).raise (τ := e) (μ' := 4 * 𝒲.κ 3) (by linarith [𝒲.unit_near k (g := 3) (by simp)]) (p := by linarith)).mono le_rfl (by linarith) (by linarith)
    · simp only [Amb.tot, Form.amb_deg, Form.amb_count, gen.2]; push_cast; linarith [(deg true).2, (deg false).2]
    · nlinarith only [vol, (𝒦.η_le 5).trans fine.small, ‹0 < e›, ‹θ₀ ≤ 1›]
  simp only [Form.space_mul] at l r bal ⊢
  have o := multiples_nearly_fill_solutions (M := M.space u) (F := (F true).space u * (F false).space u) (N := P.space u * P'.space u) fine s (by simp) (𝒲.unit_mem k (by simp)).1 t l r bal
    (w := fun _ => 2 - 2 * σ) (Bool.rec G' G) (fun _ => a) (Bool.rec (eQ' ▸ q'.valid.amb_is_space u) (eQ ▸ q.valid.amb_is_space u))
    (Bool.rec (eV' ▸ q'.built.1.amb_is_space u) (eV ▸ q.built.1.amb_is_space u)) ins (γ.times γ') ⟨by valid, by valid, by valid⟩
    (by dsimp only [cond]; exact ⟨by sites, by sites, by sites, by sites, by sites, by sites, by sites⟩) x.le w x' w'
  have _ := r.on_sites
  have i : y ≤ ball 0 := x.le.trans (by simp)
  have n := len_inf_le_of_near_inclusion (X := y ⊓ sub (M.space u * ((F true).space u * (F false).space u) * (C * C')).source) (Γ := Γ) (Z := Z) (R := 𝓛.emb u R) (θ := Θ)
    (T := ((F true).space u * (F false).space u * (C * C') * (Q.space u * Q'.space u)).sites) (by linarith) (inf_le_left.trans i) (w.le.trans (by simp))
    (M.space u * (P.space u * P'.space u)).source (by sites) (by sites) (by sites) (by sites) (by sites) (by sites) (by sites)
  grw [o, w.rank, Space.mul_source _ (C * C'), Hom.map_inf, ← inf_assoc y, inf_right_comm, len_inf_sub _ _ (C * C').source, (γ.times γ').rk_source] at n
  refine le_of_mul_le_mul_left (n.trans_eq ?_) (γ.times γ').1.rank_pos
  simp only [Form.space_mul, Space.mul_rank, Form.mul_rank, Form.space_rank, cond]
  ring

end RankTwoForms.Lift.Fixed.Window
