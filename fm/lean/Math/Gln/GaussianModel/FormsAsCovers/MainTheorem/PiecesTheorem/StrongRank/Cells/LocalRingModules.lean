import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Cells.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.DisjointSites

noncomputable section

namespace FormsAsCovers.Summit.Prime.Strong
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Matrix
open GaussianFoundations.TestsBoundedBy (even odd spare)
open _root_.FormsAsCovers.Summit.Prime.Inner _root_.FormsAsCovers.Summit.Prime.Inner.Folding
open scoped ENNReal

local notation "Cvx" => Grand.Limit.IsConvex
local notation "I" => ℕ × ℕ × ℕ

variable {B : Ground} {K L α β : Type} [OpField K] [OpField L] [Fintype α] [Fintype β] (h : B.SplitsAt tripleUltrafilter) {N U : Set Site} [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)]

theorem exists_spare (j : Site ↪ Site) {N : Set Site} (d : ∀ t, j t ∉ N) : ∃ E : Site ↪ Site, (∀ t ∈ N, E t = t) ∧ ∀ t ∉ N, E t = j t := by
  classical exact ⟨⟨fun t => if t ∈ N then t else j t, fun s t => by have := j.injective; grind⟩, fun _ m => ite_eq_left m, fun _ m => ite_eq_right m⟩

theorem move_mem (J) {x} (m : x ∈ h.ring) : QuaternionForms.move J x ∈ h.ring := let ⟨g, e⟩ := exists_move_eq J x; e ▸ Ground.IsLocal.smul m g

def moved (J : Site ↪ Site) : h.ring →+* h.ring := RingHom.restrict (moveHom J) _ _ fun _ => move_mem h J

variable (N U) in
structure Layout where
  w : Site ↪ Site
  few : N.Countable ∧ U.Countable
  far : Disjoint N U
  off (t) : w t ∉ N ∧ w t ∉ U

namespace Layout
variable (Λ : Layout N U) (c : B.Cell tripleUltrafilter) (m : ℕ)

theorem exists_first : ∃ E : Site ↪ Site, (∀ t ∈ N ∪ .range (Λ.w <| even ·), E t = t) ∧ ∀ t ∉ N ∪ .range (Λ.w <| even ·), E t = Λ.w (odd t) :=
  exists_spare (odd.trans Λ.w) fun t => by simp [Λ.off]

theorem exists_fresh : ∃ E : Site ↪ Site, (∀ t ∈ N, E t = t) ∧ ∀ t ∉ N, E t = Λ.w (odd t) := exists_spare (odd.trans Λ.w) fun _ => (Λ.off _).1

def first := Λ.exists_first.choose

def fresh := Λ.exists_fresh.choose

def back := (exists_back ((even.trans Λ.w).trans even)).choose

theorem back_spec : (∀ t, Λ.back (even (Λ.w (even t))) = even t) ∧ ∀ t ∉ Set.range (even <| Λ.w <| even ·), Λ.back t = odd t := (exists_back ((even.trans Λ.w).trans even)).choose_spec

def still : Set Site := (Set.range (Λ.w <| even ·))ᶜ

theorem back_eq {x : K} (l : Lies (.range odd ∪ even '' Λ.still) x) : QuaternionForms.move Λ.back x = od x :=
  move_congr l fun t i => Λ.back_spec.2 t (by rintro ⟨u, rfl⟩; simp [still] at i)

def ψ : h.ring →+* Op (c.Λ m).L := (moveHom Λ.back : Op (c.Λ m).L →+* _).comp ((h.loc c m).comp (moved h Λ.first))

theorem fresh_self {x : K} (l : Lies N x) : QuaternionForms.move Λ.fresh x = x := Weak.Mean.move_self l Λ.exists_fresh.choose_spec.1

theorem first_self {x : K} (l : Lies (N ∪ .range (Λ.w <| even ·)) x) : QuaternionForms.move Λ.first x = x := Weak.Mean.move_self l Λ.exists_first.choose_spec.1

theorem lies_first (x : K) : Lies Uᶜ (QuaternionForms.move Λ.first x) := (lies_move _ (Nominal.lies x)).mono <| Set.image_subset_iff.2 fun t _ n =>
  (em _).elim (fun i => by rw [first, Λ.exists_first.choose_spec.1 t i] at n; exact i.elim (Set.disjoint_left.1 Λ.far · n) fun ⟨_, e⟩ => (Λ.off _).2 (e ▸ n))
    fun i => (Λ.off _).2 (Λ.exists_first.choose_spec.2 t i ▸ n)

theorem ψ_fresh (x) : Λ.ψ h c m (moved h Λ.fresh x) = od (h.loc c m (moved h Λ.first (moved h Λ.fresh x))) := by
  have : Lies Λ.still (moved h Λ.first (moved h Λ.fresh x)).1 := (lies_move _ (lies_move _ (Nominal.lies x.1))).mono <| by
    rintro _ ⟨_, ⟨t, -, rfl⟩, rfl⟩
    by_cases i : t ∈ N
    · rw [fresh, Λ.exists_fresh.choose_spec.1 t i, first, Λ.exists_first.choose_spec.1 t (.inl i)]; exact fun ⟨_, e⟩ => (Λ.off _).1 (e ▸ i)
    · rw [fresh, Λ.exists_fresh.choose_spec.2 t i, first, Λ.exists_first.choose_spec.2 _ (by simp [Λ.off])]; simp [still]
  obtain ⟨S, sub, few, l⟩ := this.exists_countable
  exact Λ.back_eq ((Weak.lies_of_spare few fun g f => (Ground.IsLocal.loc_smul (Subtype.prop (moved h _ _)) g).symm.trans (congrArg (c.loc m) (l.fixed f))).mono
    (Set.union_subset_union_right _ (Set.image_mono sub)))

theorem exists_projection {x : UltraPower B.E tripleUltrafilter} (l : Lies N x) : ∃ P : h.ring, P * P = P ∧ (∀ y, x * y = 0 ↔ P.1 * y = y) ∧
    ∀ c m, ∃ q, Λ.ψ h c m P = od q ∧ q * q = q ∧ q.range = c.space x m := by
  obtain ⟨a, -, idem, ⟨zero, small⟩, range⟩ := h.exists_space (l.mono (show N ⊆ ∅ᶜ by simp)) Set.countable_empty
  rw [_root_.map_mul] at idem
  obtain ⟨t, e⟩ : ∃ t, t * x = 1 - B.generic tripleUltrafilter a := by
    obtain ⟨t, reg, -⟩ := Mx.regular (diagonal fun _ : Unit => x)
    have := Model.rk_frobenius (diagonal fun _ : Unit => x) (diagonal fun _ => 1 - B.generic tripleUltrafilter a) (1 - t * diagonal fun _ => x)
    simp only [diagonal_mul_diagonal, mul_one_sub x, zero, sub_zero] at this
    rw [mul_one_sub (diagonal fun _ : Unit => x), ← mul_assoc, reg, sub_self] at this
    have k := congrFun₂ (Mx.rk_eq_zero.1 ((Mx.rk_nonneg ((diagonal fun _ : Unit => 1 - B.generic tripleUltrafilter a) * (1 - t * diagonal fun _ => x))).antisymm' (by
      rw [Mx.rk_zero, Mx.rk_diagonal, Mx.rk_diagonal, Fintype.sum_unique, Fintype.sum_unique, rkOf_field, rkOf_field] at this; linarith))) () ()
    exact ⟨(1 - B.generic tripleUltrafilter a) * t () (), Eq.symm (by simpa [mul_one_sub, sub_eq_zero, mul_assoc] using k)⟩
  have key (f : UltraPower B.E tripleUltrafilter →+* _) (k : f x = x) y : x * y = 0 ↔ f (B.generic tripleUltrafilter a) * y = y :=
    ⟨fun z => by have := congrArg (f · * y) e; simp only [_root_.map_mul, k, mul_assoc, z, map_sub, _root_.map_one, mul_zero, one_sub_mul] at this; exact (sub_eq_zero.1 this.symm).symm,
      fun z => by rw [← z, ← mul_assoc, ← k, ← _root_.map_mul, zero]; simp⟩
  have null f k : x * (f : UltraPower B.E tripleUltrafilter →+* _) (B.generic tripleUltrafilter a) = 0 := (key f k _).2 (by rw [← _root_.map_mul, idem])
  let p : h.ring := ⟨_, h.isLocal a⟩; let q := moved h Λ.first (moved h Λ.fresh p)
  have i : IsIdempotentElem p := Subtype.ext idem
  have k : ((moveHom Λ.first : UltraPower B.E tripleUltrafilter →+* _).comp (moveHom Λ.fresh)) x = x := (congrArg (QuaternionForms.move Λ.first) (Λ.fresh_self l)).trans (Λ.first_self (l.mono Set.subset_union_left))
  refine ⟨moved h Λ.fresh p, i.map _, key (moveHom Λ.fresh) (Λ.fresh_self l), fun c m => ⟨_, Λ.ψ_fresh h c m p, ((i.map _).map _).map _, ?_⟩⟩
  have le {p q : h.ring} (e : p.1 * q = q) : (h.loc c m q).range ≤ (h.loc c m p).range := by
    rw [← show p * q = q from Subtype.ext e, _root_.map_mul, ← FormsAsCovers.Tuples.img_range]; exact FormsAsCovers.Tuples.img_le_range ..
  rw [← range, ← h.loc_mk]
  exact (le (p := p) (q := q) ((key (.id _) rfl _).1 (null _ k))).antisymm (le (p := q) (q := p) ((key _ k _).1 zero))

variable {c m}

theorem rk_eq {q q' : K} (i : q * q = q) (T : Matrix β α K) : Rk ((power (QuaternionForms.img q') α).map (Mx.lin T)) (power (QuaternionForms.img q) β) = .ofReal (Mx.rk (T.map ((1 - q) * · * q'))) := by
  classical
  rw [← Mx.Rk_img, show power (QuaternionForms.img q) β = (Mx.lin (diagonal fun _ : β => 1 - q)).ker from Submodule.ext fun v => by
    simp only [Submodule.mem_pi, Set.mem_univ, true_implies, QuaternionForms.mem_img, LinearMap.mem_ker, Mx.lin_apply, funext_iff, mulVec_diagonal, Pi.zero_apply, one_sub_mul, sub_eq_zero]
    exact forall_congr' fun _ => ⟨fun ⟨_, e⟩ => by rw [e, ← mul_assoc, i], fun e => ⟨_, e⟩⟩, ← Rk.map_bot,
    show power (QuaternionForms.img q') α = Mx.img (diagonal fun _ => q') by ext; simp [Mx.img, QuaternionForms.mem_img, dvd_def, funext_iff, mulVec_diagonal, Classical.skolem, eq_comm], ← Mx.img_mul, ← Mx.img_mul]
  congr 2; ext : 1; simp [mul_assoc]

variable {Z Z' : c.Sub} (z : c.IsSub U Z) (z' : c.IsSub U Z') (le : Z ≤ Z')

variable (m) in
def edge := (exists_proj (z.lies m)).choose

variable (m) in
theorem edge_spec : edge m z * edge m z = edge m z ∧ (edge m z).range = Z m ∧ Lies (.range odd ∪ even '' U) (edge m z) := (exists_proj (z.lies m)).choose_spec

theorem back_edge : (moveHom Λ.back : Op (c.Λ m).L →+* _) (edge m z) = od (edge m z) :=
  Λ.back_eq ((edge_spec m z).2.2.mono (Set.union_subset_union_right _ (Set.image_mono fun _ n ⟨_, e⟩ => (Λ.off _).2 (e ▸ n))))

theorem keeps_edge (x) : od (edge m z) ∣ Λ.ψ h c m x * od (edge m z) := by
  rw [← Λ.back_edge, ψ, RingHom.comp_apply, ← _root_.map_mul]
  refine map_dvd _ (Inner.Folding.dvd_of_le (edge_spec m z).1 ?_)
  rw [← FormsAsCovers.Tuples.img_range, (edge_spec m z).2.1]
  exact z.keeps_loc Λ.few.2 (moved h Λ.first x).2 (Λ.lies_first x.1) m

abbrev rep (φ : Op (c.Λ m).L →+* L) : Rep L h.ring :=
  have k {Z} (z : c.IsSub U Z) x {v} (i : v ∈ QuaternionForms.img (φ (od (edge m z)))) : φ (Λ.ψ h c m x) * v ∈ QuaternionForms.img (φ (od (edge m z))) :=
    QuaternionForms.mem_img.2 ((map_dvd φ (Λ.keeps_edge h z x)).trans (by rw [_root_.map_mul]; exact mul_dvd_mul_left _ (QuaternionForms.mem_img.1 i)))
  ⟨φ.comp (Λ.ψ h c m), _, _, fun _ i => QuaternionForms.mem_img.2 ((map_dvd φ (map_dvd od (Inner.Folding.dvd_of_le (edge_spec m z').1 (by simpa only [edge_spec] using le m)))).trans (QuaternionForms.mem_img.1 i)),
    fun x _ => ⟨k z x, k z' x⟩⟩

theorem rank_rep (φ : Op (c.Λ m).L →+* L) {c' : B.Cell tripleUltrafilter} {a : ℝ} (same : ∀ ⦃w⦄, B.IsLocal w → Lies Uᶜ w → exc (FormsAsCovers.Tuples.img (c.loc m w) (Z' m)) (Z m) = a * ‖c'.loc m w‖)
    (T : Matrix β α h.ring) : (Λ.rep h z z' le φ).rank T = .ofReal (a * Mx.rk ((T.map (moved h Λ.first · |>.1)).map (c'.loc m))) := by
  obtain ⟨n, w, loc, off, fold⟩ := h.exists_fold (T := U) (x := T.map (moved h Λ.first · |>.1)) (fun _ _ => ⟨Subtype.prop _, Λ.lies_first _⟩) Λ.few.2 subset_rfl
  have x := fold c m ((lying _ _).sub_mem (one_mem _) (edge_spec m z).2.2) (edge_spec m z').2.2; have y := fold c' m (.of_fixed smul_one) (.of_fixed smul_one)
  rw [mul_assoc, Inner.Folding.Deep.norm_one_sub_mul_eq_excess (edge_spec m z).1, ← FormsAsCovers.Tuples.img_range, (edge_spec m z).2.1, (edge_spec m z').2.1, same loc off, mul_left_comm] at x
  simp only [one_mul, mul_one] at y
  refine (rk_eq ((IsIdempotentElem.map (edge_spec m z).1 od).map φ) _).trans (congrArg _ (.trans (.trans (congrArg Mx.rk (Matrix.ext fun _ _ => ?_))
    (Weak.Action.rk_map (φ.comp (moveHom Λ.back)) _)) (x.trans (congrArg _ y.symm))))
  simp only [map_apply, _root_.map_mul, map_sub, _root_.map_one]; simp only [RingHom.comp_apply, Λ.back_edge]; rfl

theorem rank_generic (T : Matrix β α h.ring) : (Rep.generic h.ring).rank T = .ofReal (Mx.rk (T.map (moved h Λ.first · |>.1))) :=
  .trans (by simp [Rep.rank, ← Mx.Rk_img, Mx.img]) (congrArg _ (Weak.Action.rk_map (moveHom Λ.first : UltraPower B.E tripleUltrafilter →+* _) (T.map h.ring.subtype)).symm)

theorem tendsto_first {A : B.Tame tripleUltrafilter} (c : B.Cell tripleUltrafilter) {T : Matrix β α h.ring} (tame : ∀ i j, (T i j).1 ∈ Set.range A.ι) :
    Tendsto (fun m => ENNReal.ofReal (Mx.rk ((T.map (moved h Λ.first · |>.1)).map (c.loc m)))) (hyperfilter ℕ) (𝓝 ((Rep.generic h.ring).rank T)) := by
  choose M e using tame
  have eq : T.map (moved h Λ.first · |>.1) = (Matrix.of (QuaternionForms.move Λ.first <| M · ·)).map A.ι := Matrix.ext fun i j => (congrArg (QuaternionForms.move Λ.first) (e i j).symm).trans (map_move _ A.ι (map_smul A.ι) _).symm
  rw [Λ.rank_generic, eq, Mx.rk_map (φ := A.ι) A.ι.rank_map]
  exact ENNReal.tendsto_ofReal (h.tendsto_mat c fun i j => (congrArg B.IsLocal (congrFun₂ eq i j)).mp (moved h Λ.first (T i j)).2)

end Layout

variable {P : Type} [Limit.Divisors P] {d : ℕ} {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {a b : Deg H} {s : 𝕐.Ring} (R : Inner 𝕐 H A)

variable (N U) in
structure SheafLayout extends Layout N U where
  J : Site ↪ Site
  site (t) : R.site (J t) = w (even t)
  rows : B.rows ⊆ N

theorem nonempty_sheafLayout (n : N.Countable) (u : U.Countable) (far : Disjoint N U) (rows : B.rows ⊆ N) : Nonempty (SheafLayout N U R) :=
  let ⟨J⟩ := (Cardinal.mk_compl_of_infinite _ (((n.union u).preimage R.site.injective).le_aleph0.trans_lt Cardinal.aleph0_lt_mk)).ge
  ⟨⟨(J.trans (.subtype _)).trans R.site, ⟨n, u⟩, far, fun t => not_or.1 (J t).2⟩, even.trans (J.trans (.subtype _)), fun _ => rfl, rows⟩

namespace SheafLayout
variable {R} (Λ : SheafLayout N U R)

def act (a b : Deg H) (s : 𝕐.Ring) := (R.act a b fun _ => QuaternionForms.move Λ.J s).map A.ι

variable (p : Cvx a.1) (q : Cvx b.1) (k : s ∈ 𝕐.all.sec ↑(b - a))
include p q k

theorem joins : Joins a b fun _ : I => QuaternionForms.move Λ.J s := let ⟨g, e⟩ := exists_move_eq Λ.J s; ⟨p, q, fun _ => e ▸ 𝕐.hasSwaps.copy g k⟩

theorem move_act {S} (count : S.Countable) (l : Lies S s) (g : 𝔖) {E : Site ↪ Site} (rows : ∀ t ∈ B.rows, E t = t) (on : ∀ t ∈ S, E (R.site t) = Λ.w (even (g t))) (i j) :
    QuaternionForms.move E (A.ι (R.act a b (fun _ => s) i j)) = Λ.act a b (g • s) i j := by
  obtain ⟨γ, e⟩ := Site.exists_extend count (g.toEmbedding.trans Λ.J).injective.injOn
  have fix t (m : t ∈ B.rows) := γ.viaEmbedding_apply_of_notMem R.site t fun n => R.range_site.le n m
  have turn := γ.viaEmbedding_apply R.site; have eq := R.smul (s := fun _ => s) ⟨p, q, fun _ => k⟩ fix turn
  rw [act, show QuaternionForms.move Λ.J (g • s) = γ • s from (move_eq (g := γ * g⁻¹) _ (l.image g) (Set.forall_mem_image.2 fun t n => by simpa using e t n)).trans (by simp [mul_smul]),
    map_apply, show (fun _ : I => γ • s) = γ • fun _ => s from rfl, eq, Matrix.smul_apply, _root_.map_smul]
  exact move_eq _ (A.ι.lies_iff.2 (((R.lies (s := fun _ => s) ⟨p, q, fun _ => k⟩ (lies_pi.2 fun _ => l)).apply i).apply j))
    (by rintro t (n | ⟨t, n, rfl⟩); exacts [(fix t n).trans (rows t n).symm, by rw [turn, on t n, e t n, ← Λ.site]; rfl])

omit p q k in
theorem exists_embedding_fixing_rows : ∃ E : Site ↪ Site, (∀ t ∈ B.rows, E t = t) ∧ ∀ t, E (R.site t) = Λ.w (even t) := by
  obtain ⟨E, one, rest⟩ : ∃ E : Site → Site, (∀ t, E (R.site t) = R.site (Λ.J t)) ∧ ∀ t, (¬∃ u, R.site u = t) → E t = t := ⟨_, R.site.injective.extend_apply _ _, Function.extend_apply' _ id⟩
  refine ⟨⟨E, fun s t e => ?_⟩, fun t m => rest t (R.range_site.le · m), fun t => (one t).trans (Λ.site t)⟩
  obtain ⟨s, rfl⟩ | x := em (∃ u, R.site u = s) <;> obtain ⟨t, rfl⟩ | y := em (∃ u, R.site u = t)
  exacts [by simpa [one] using e, (y ⟨_, (one s).symm.trans (e.trans (rest t y))⟩).elim, (x ⟨_, (one t).symm.trans (e.symm.trans (rest s x))⟩).elim, by rwa [rest s x, rest t y] at e]

theorem lies_act {S} (count : S.Countable) (l : Lies S s) (i j) : Lies (B.rows ∪ (Λ.w <| even ·) '' S) (Λ.act a b s i j) := by
  obtain ⟨E, x, y⟩ := Λ.exists_embedding_fixing_rows
  rw [← one_smul 𝔖 s, ← Λ.move_act p q k count l 1 x fun t _ => y t]
  exact (lies_move E (A.ι.lies_iff.2 (((R.lies (s := fun _ => s) ⟨p, q, fun _ => k⟩ (lies_pi.2 fun _ => l)).apply i).apply j))).mono
    (by rintro _ ⟨t, n | ⟨t, n, rfl⟩, rfl⟩; exacts [.inl ((x t n).symm ▸ n), .inr ⟨t, n, (y t).symm⟩])

theorem ψ_act (c m i j) {x : h.ring} (e : x = Λ.act a b s i j) : Λ.ψ h c m x = (R.cone h c m).act a b s i j := by
  obtain ⟨⟨S, -, count, l⟩, E, u, v⟩ := And.intro (Nominal.lies s).exists_countable Λ.exists_embedding_fixing_rows
  have few : (B.rows ∪ R.site '' S).Countable := (B.countable.mono Set.subset_union_left).union (count.image _)
  obtain ⟨g, turn⟩ := Site.exists_extend few E.injective.injOn
  have on := A.ι.lies_iff.2 (((R.lies (s := fun _ => s) ⟨p, q, fun _ => k⟩ (lies_pi.2 fun _ => l)).apply i).apply j)
  have loc := R.isLocal (s := fun _ => s) ⟨p, q, fun _ => k⟩ i j
  change QuaternionForms.move Λ.back (c.loc m (QuaternionForms.move Λ.first x.1)) = QuaternionForms.move _ (c.loc m (A.ι (R.act a b (fun _ => s) i j)))
  have lies := Weak.lies_of_spare few fun g f => (loc.loc_smul (c := c) (m := m) g).symm.trans (congrArg (c.loc m) (on.fixed f))
  rw [e, Λ.first_self ((Λ.lies_act p q k count l i j).mono (Set.union_subset_union Λ.rows (Set.image_subset_range ..)))]
  nth_rw 1 [← one_smul 𝔖 s, ← Λ.move_act p q k count l 1 u fun t _ => v t, move_eq E on turn, loc.loc_smul, ← move_eq (spare g).toEmbedding lies fun _ _ => rfl, move_move]
  obtain ⟨back, rest⟩ := (exists_back (R.site.trans even)).choose_spec
  refine move_congr lies ?_
  rintro _ (⟨t, rfl⟩ | ⟨t, n, rfl⟩)
  · exact .trans (by simpa using Λ.back_spec.2 (odd t) (by simp)) (rest _ (by simp)).symm
  simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, TestsBoundedBy.spare_even, turn t n]
  obtain n | ⟨t, -, rfl⟩ := n
  · rw [u t n]
    exact (Λ.back_spec.2 _ fun ⟨_, e⟩ => (Λ.off _).1 (even.injective e ▸ Λ.rows n)).trans (rest _ fun ⟨_, e⟩ => R.range_site.le ⟨_, even.injective e⟩ n).symm
  rw [v, Λ.back_spec.1]; exact (back t).symm

omit p q k

def toFresh {S : Acts h.ring 𝕐 R.n} (eq : ∀ {a b : Deg H} {s}, Cvx a.1 → Cvx b.1 → s ∈ 𝕐.all.sec ↑(b - a) → ∀ i j, S a b s i j = Λ.act a b s i j) : Fresh S where
  e := moveHom Λ.fresh
  mem _ := move_mem h _
  central {_ _ s} p q k z i j := by
    rw [eq p q k]; exact Λ.fresh_self ((Λ.lies_act p q k Set.countable_empty (.of_fixed (Inner.central_fixed · ⟨s, z⟩)) i j).mono (by simpa using Λ.rows))
  copy s t fin := by
    have := fin.to_subtype
    obtain ⟨⟨T, -, count, l⟩, V, few, on⟩ := And.intro (Nominal.lies s).exists_countable (exists_lies fun x : t => x.1)
    replace few := few.union Λ.few.1
    obtain ⟨⟨g, far⟩, γ, e⟩ := And.intro (Site.exists_disjoint count (few.preimage (even.trans Λ.w).injective)) (Site.exists_extend few Λ.fresh.injective.injOn)
    have turn u : (g⁻¹.viaEmbedding (even.trans Λ.w)) (Λ.w (even (g u))) = Λ.w (even u) := (g⁻¹.viaEmbedding_apply (even.trans Λ.w) _).trans (by simp)
    obtain ⟨π, x, y⟩ := Site.exists_glue₂ few (count.image (Λ.w <| even <| g ·)) γ (g⁻¹.viaEmbedding (even.trans Λ.w))
      (Set.disjoint_right.2 (Set.forall_mem_image.2 fun u n k => Set.disjoint_left.1 far k ⟨u, n, rfl⟩)) <| Set.disjoint_left.2 <| by
        rintro _ ⟨v, n, rfl⟩ ⟨_, ⟨u, -, rfl⟩, k⟩
        rw [turn, e v n, Layout.fresh] at k
        by_cases i : v ∈ N; exacts [(Λ.off _).1 ((k.trans (Λ.exists_fresh.choose_spec.1 v i)).symm ▸ i), by simp [Λ.exists_fresh.choose_spec.2 v i] at k]
    refine ⟨g, MulSemiringAction.toRingHom 𝔖 _ π, fun v n => (move_eq _ ((on.apply ⟨v, n⟩).mono Set.subset_union_left) fun u k => (x u k).trans (e u k)).symm, fun p q k i j => ?_⟩
    obtain ⟨E, u, v⟩ := Λ.exists_embedding_fixing_rows
    have key γ {E} := Λ.move_act (E := E) p q (𝕐.hasSwaps.copy g k) (count.image g) (l.image g) γ
    rw [eq p q k, eq p q (𝕐.hasSwaps.copy g k)]
    conv_rhs => rw [← inv_smul_smul g s, ← key g⁻¹ (E := E.trans π.toEmbedding) (fun t n => (congrArg π (u t n)).trans ((x t (.inr (Λ.rows n))).trans
      ((e t (.inr (Λ.rows n))).trans (Λ.exists_fresh.choose_spec.1 t (Λ.rows n))))) (Set.forall_mem_image.2 fun t n => by simp [v, y _ ⟨t, n, rfl⟩, turn])]
    rw [← move_move, key 1 u fun t _ => v t, one_smul]; exact (move_eq π.toEmbedding (Nominal.lies _) fun _ _ => rfl).symm

end SheafLayout

end FormsAsCovers.Summit.Prime.Strong
