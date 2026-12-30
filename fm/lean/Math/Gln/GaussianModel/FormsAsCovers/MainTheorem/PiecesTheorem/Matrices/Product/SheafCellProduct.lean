import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Product.DiffuseCover
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Product.WeakModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.Restriction

noncomputable section

namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over Matrix Finset
open GaussianFoundations.TestsBoundedBy (even odd spare halves)
open Weak (ample isConvex_of_ample)
open Weak.Mean (halfOddEmbedding)

local notation "I" => ℕ × ℕ × ℕ

variable {B : Ground} {P J ι : Type} [Divisors P] [Fintype ι] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {a b v : Deg H} {s : Y.Ring}
  {𝒰 : Ultrafilter J} {f : Y.C →ₒ B.E} {ω r : ℝ}

local notation "𝐡" => Tests.Space.polar H

theorem exists_unmove {K : Type} [OpField K] {J : Site ↪ Site} {x : K} (o : Lies (.range J) x) : ∃ c, QuaternionForms.move J c = x := by
  obtain ⟨S, sub, s, l⟩ := o.exists_countable
  obtain ⟨g, e⟩ := Site.exists_extend (s.preimage J.injective) J.injective.injOn
  exact ⟨_, (move_eq _ ((l.image g⁻¹).mono (Set.image_subset_iff.2 fun _ m => by
    obtain ⟨t, rfl⟩ := sub m; rwa [Set.mem_preimage, g.inv_eq_iff_eq.2 (e t m).symm])) e).trans (smul_inv_smul ..)⟩

def conjugate {S : Type} [Ring S] (θ : Sˣ) : S →+* S := .mk' ⟨⟨(θ⁻¹.1 * · * θ), by simp⟩, by simp [mul_assoc]⟩ (by simp [mul_add, add_mul])

theorem conjugate_apply {S : Type} [Ring S] (θ : Sˣ) (x) : conjugate θ x = θ⁻¹.1 * x * θ := rfl

theorem map_conjugate {S K : Type} [Ring S] [Ring K] (φ : S →+* K) (θ x) : φ (conjugate θ x) = conjugate (θ.map φ.toMonoidHom) (φ x) := by simp [conjugate_apply]

theorem Ground.exists_worst [DecidableEq ι] {α C : Type} [Fintype α] [OpField C] {g : C →ₒ B.E} (range : B.consts = g.toRingHom.range) {J : Site ↪ Site} (off : Set.range J = B.rowsᶜ)
    (m N : ℕ) (pos : 0 ≤ r) (le : ω ≤ r) (T : Matrix α ι B.ring) : ∃ U : Matrix ι ι B.consts, (∀ i j, Lies B.rowsᶜ (U i j).1) ∧ Mx.rk (U.map B.consts.subtype) ≤ N * r ∧ ∀ x : Matrix ι ι _,
      (∀ ⦃K : Type⦄ [OpField K] (r : B.ring →+* K), (∀ x, ‖r x‖ = B.depth m x) → ω ≤ Mx.rk ((T * ((1 - U) * x).map (Subring.inclusion B.le)).map r)) → B.Spans m N ω T := by
  by_contra! no
  obtain ⟨_, -, bad⟩ := no 0 (fun _ _ => .of_fixed smul_zero) (by simp; positivity)
  refine bad fun K β _ _ r E rank o few => ?_
  obtain ⟨φ, val⟩ : ∃ φ : C →+* B.consts, ∀ x, (φ x).1 = g (QuaternionForms.move J x) := ⟨(g.toRingHom.comp (moveHom J)).codRestrict _ fun _ => range.ge ⟨_, rfl⟩, fun _ => rfl⟩
  have each i j : ∃ y, φ y = E i j := let ⟨y, e⟩ := range.le (E i j).2
    (exists_unmove (J := J) (x := y) (g.lies_iff.1 (off ▸ (congrArg (Lies _) e).mpr (o i j)))).imp fun t (k : QuaternionForms.move J t = y) => Subtype.ext ((val t).trans ((congrArg g k).trans e))
  choose E' e using each
  obtain rfl : (Matrix.of E').map φ = E := Matrix.ext e
  obtain ⟨W, reg, -⟩ := Mx.regular (.of E')
  obtain ⟨x, big, -⟩ := no ((W * Matrix.of E').map φ) (fun i j => (val _).symm ▸ g.lies_iff.2 ((lies_move J (Nominal.lies _)).mono (off ▸ Set.image_subset_range ..)))
    ((Weak.Action.rk_map (B.consts.subtype.comp φ) (W * Matrix.of E')).trans_le ((Mx.rk_mul_le_right ..).trans ((Weak.Action.rk_map (B.consts.subtype.comp φ) _).ge.trans (few.trans (by gcongr)))))
  exact ⟨_, by rw [← Matrix.mul_assoc, Matrix.mul_sub, ← Matrix.map_mul, ← Matrix.mul_assoc, reg]; simp, big r rank⟩

def inward : Site ↪ Site := halves.symm.toEmbedding.trans (.trans (.sumMap (.refl _) halfOddEmbedding) halves.toEmbedding)

@[simp] theorem inward_even (t) : inward (even t) = even t := by simp [inward, even]

@[simp] theorem inward_odd (t) : inward (odd t) = odd (halfOddEmbedding t) := by simp [inward, odd]

variable (f) in
def Ground.Cell.IsEven (c : B.Cell 𝒰) (m : ℕ) [Consts Y.C (Op (c.Λ m).L)] : Prop := ∀ x a, a.1 = (fun _ => f x) → c.ρ m a = ev (Variety.emb Y.C (Op (c.Λ m).L) x)

theorem Ground.Cell.exists_even (c : B.Cell 𝒰) (m) (mem : ∀ x, f x ∈ B.consts) : ∃ _ : Consts Y.C (Op (c.Λ m).L), c.IsEven f m := by
  let φ := (c.ρ m).comp (((Pi.constRingHom J _).comp f.toRingHom).codRestrict (B.seqs J) fun x => B.mem_seqs.2 fun _ => B.le (mem x))
  choose k e using fun x => Weak.exists_even (x := φ x) (c.const m fun _ => mem x)
  have inj : Function.Injective (ev : Op (c.Λ m).L →+* _) := (injective_iff_map_eq_zero _).2 fun x z => norm_eq_zero.1 (by rw [← norm_hom ev x, z, norm_zero])
  exact ⟨⟨⟨.mk' ⟨⟨k, inj (by simp [e])⟩, fun _ _ => inj (by simp [e])⟩ fun _ _ => inj (by simp [e]), fun g x => inj ((e _).trans
    ((c.smul m g (funext fun _ => f.map_smul' g x)).trans ((congrArg _ (e x).symm).trans (Weak.Mean.smul_move (TestsBoundedBy.spare_even g) _)))), fun _ => norm_hom ..⟩⟩,
    fun x a q => (congrArg _ (Subtype.ext q)).trans (e x).symm⟩

namespace Inner
variable (R : Inner Y H A) (h : B.SplitsAt tripleUltrafilter) (c : B.Cell tripleUltrafilter) (m : ℕ)

open Classical in
def rows : Weak.Rows (Op (c.Λ m).L) (ample H) R.n Y.all.sec where
  act a b s := if ample H a ∧ ample H b then (R.cone h c m).act a b s else 0
  add k l := by split_ifs with g; exacts [(R.cone h c m).add (isConvex_of_ample g.1) (isConvex_of_ample g.2) k l, (add_zero _).symm]
  mul {a _ e _ _} g k l := by
    by_cases p : ample H a <;> by_cases q : ample H e <;> simp only [g, p, q, and_self, and_false, false_and, ite_true, ite_false, Matrix.mul_zero, Matrix.zero_mul]
    exact (R.cone h c m).mul (isConvex_of_ample p) (isConvex_of_ample g) (isConvex_of_ample q) k l
  off _ g := ite_eq_right g
  one := Y.all.one_mem_sub

theorem rows_act (p : ample H a) (q : ample H b) : (R.rows h c m).act a b s = (R.on c m a b fun _ => s).map R.hide := ite_eq_left ⟨p, q⟩

theorem dim_rows (p : ample H a) : (R.rows h c m).dim a = Mx.rk (R.act a a 1) := by
  rw [← R.dim_module h c m (isConvex_of_ample p), ← reach_one, R.reach_module h c m (s := 1) (.one (isConvex_of_ample p)), Weak.Rows.dim, R.rows_act h c m p p, Weak.Action.rk_map]

theorem cone_smul (p : Grand.Limit.IsConvex a.1) (q : Grand.Limit.IsConvex b.1) (k : s ∈ Y.all.sec ↑(b - a)) (g : 𝔖) :
    (R.cone h c m).act a b (g • s) = spare g • (R.cone h c m).act a b s := by
  obtain ⟨back, rest⟩ := (exists_back (R.site.trans even)).choose_spec
  refine (congrArg (Matrix.map · _) (R.on_smul c m (s := fun _ => s) (g := g) ⟨p, q, fun _ => k⟩
    (fun t m => g.viaEmbedding_apply_of_notMem _ t fun n => R.range_site.le n m) (g.viaEmbedding_apply _))).trans (Matrix.ext fun _ _ => (Weak.Mean.smul_move (fun t => ?_) _).symm)
  obtain ⟨t, rfl⟩ | y := em (∃ u, R.site.trans even u = t)
  · rw [back, TestsBoundedBy.spare_even, ← back]; simp [Equiv.Perm.viaEmbedding_apply]
  rw [show spare (g.viaEmbedding R.site) t = t by
    obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := TestsBoundedBy.even_or_odd t; exacts [by simp [g.viaEmbedding_apply_of_notMem R.site t (by simpa using y)], by simp], rest t y, TestsBoundedBy.spare_odd]

theorem hide_eq {K : Type} [OpField K] {x : K} (l : Lies (.range odd ∪ even '' B.rows) x) : R.hide x = od x := move_congr l fun t k =>
  (exists_back (R.site.trans even)).choose_spec.2 t (by rintro ⟨t, rfl⟩; exact R.range_site.le ⟨t, rfl⟩ (by simpa using k))

theorem exists_one (p : Grand.Limit.IsConvex a.1) : ∃ E : Matrix _ _ R.C, E.map R.κ.toRingHom = R.act a a 1 ∧ ∀ x, R.j (QuaternionForms.move R.site x) ⫫ E := by
  choose E l e using fun i j => R.one i j p
  exact ⟨.of E, Matrix.ext e, fun x => (R.j.lies_iff.2 (lies_move R.site (Nominal.lies x))).apart (y := E) (lies_pi.2 fun i => lies_pi.2 (l i))
    (by rw [Set.image_univ, R.range_site]; exact disjoint_compl_left.mono_right R.room.1)⟩

include h in
theorem le_rk {u : I → Y.Ring} (p : Joins a (a + v) u) (cv : Grand.Limit.IsConvex v.1) (large : ∀ q, r ≤ ‖Y.fn (u q)‖)
    (k : ∀ s, Joins a (a + v) s → IsUnit (Y.seq s) → Mx.rk (R.act a a 1) ≤ Mx.rk (R.on c m a (a + v) s) + ω) : Mx.rk (R.act a a 1) * r ≤ Mx.rk (R.on c m a (a + v) u) + ω := by
  choose z n x l unit using fun q => exists_completion cv (add_sub_cancel_left a v ▸ p.3 q)
  have one : Joins a a (Y.const <| x ·) := ⟨p.1, p.1, fun _ => const_mem_sub ..⟩
  have two : Joins a (a + v) z := ⟨p.1, p.2, fun q => mem_step (n q) a⟩
  specialize k (u + z * (Y.const <| x ·)) ⟨p.1, p.2, fun q => add_mem (p.3 q) ((two.mul one).3 q)⟩ ((Pi.isUnit_iff.2 unit).map Y.seq)
  obtain ⟨E, e, apart⟩ := R.exists_one p.1
  have small : ‖mk₃ (UltraPower.mk late <| x ·)‖ ≤ 1 - r := le_of_tendsto' (tendsto_mk₃ _) fun q => by linarith [l q, large q]
  have : Mx.rk (R.on c m a a (Y.const <| x ·)) = ‖mk₃ (UltraPower.mk late <| x ·)‖ * Mx.rk (R.act a a 1) := by
    rw [on, R.const x p.1, ← e, show ∀ y, R.κ y • E.map R.κ.toRingHom = _ from fun y => (Matrix.map_smul' R.κ.toRingHom y E R.κ.toRingHom.map_mul).symm, Weak.Action.rk_map]
    refine (Weak.Action.rk_map ((h.loc c m).comp ((A.ι.comp R.κ).toRingHom.codRestrict _ fun x => R.isLocal_κ h ⟨x, rfl⟩)) (R.j _ • E)).trans ((Mx.rk_smul (apart _)).trans ?_)
    exact congrArg (· * _) ((R.j.rank_map _).trans (norm_hom (moveHom R.site) _))
  grw [R.on_add h c m p (two.mul one), Mx.rk_add_le, ← R.on_mul h c m one two, Mx.rk_mul_le_right, this] at k
  nlinarith [Mx.rk_nonneg (R.act a a 1)]

theorem exists_comb (p : Grand.Limit.IsConvex a.1) (q : Grand.Limit.IsConvex b.1) {s : ι → Y.Ring} (k : ∀ i, s i ∈ Y.all.sec ↑(b - a)) (x : I → ι → Y.C) : ∃ u, Joins a b u ∧
    (∀ q, Y.fn (u q) = Free.comb (Y.fn <| s ·) (x q)) ∧ R.act a b u = ∑ i, MulOpposite.op (R.κ (R.j (QuaternionForms.move R.site (mk₃ (x · i))))) • R.act a b fun _ => s i := by
  choose y e using fun q i => UltraPower.mk_surjective late (x q i)
  have one i : Joins a a (Y.const <| y · i) := ⟨p, p, fun _ => const_mem_sub ..⟩
  have two i : Joins a b fun _ => s i := ⟨p, q, fun _ => k i⟩
  obtain ⟨E, val, apart⟩ := R.exists_one p
  refine ⟨_, ⟨p, q, fun q => by rw [Finset.sum_apply]; exact sum_mem fun i _ => ((two i).mul (one i)).3 q⟩, fun q => ?_, (R.act_sum p q (fun i => (two i).mul (one i)) univ).trans (sum_congr rfl fun i _ => ?_)⟩
  · rw [Finset.sum_apply, map_sum]; exact sum_congr rfl fun i _ => by rw [Pi.mul_apply, _root_.map_mul, fn_const, e]; rfl
  have comm z : R.κ (R.j (QuaternionForms.move R.site z)) • R.act a a 1 = MulOpposite.op (R.κ (R.j (QuaternionForms.move R.site z))) • R.act a a 1 :=
    val ▸ Matrix.ext fun i j => (((apart z).symm.of fun _ e => congrFun₂ e i j).commute.map R.κ).symm
  rw [← R.mul (one i) (two i), R.const _ p, comm, Matrix.mul_smul, R.mul (.one p) (two i), mul_one]; simp only [e]

variable {R c m} [Consts Y.C (Op (c.Λ m).L)] (thick : R.IsThick) (based : R.IsBased f) (plain : c.IsEven f m)

include thick in
theorem IsThick.eventually (h : B.SplitsAt tripleUltrafilter) (c : B.Cell tripleUltrafilter) (e) {ε : ℝ} (p : 0 < ε) : ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ a, ample H a → a = e ∨ a + θ • 𝐡 = e →
    Mx.rk (R.act (a + θ • 𝐡) (a + θ • 𝐡) 1) ≤ Mx.rk (R.act a a 1) + ε ∧
      ∀ m s, Joins a (a + θ • 𝐡) s → IsUnit (Y.seq s) → Mx.rk (R.act a a 1) ≤ Mx.rk (R.on c m a (a + θ • 𝐡) s) + ε := by
  filter_upwards [thick c e ε p, self_mem_nhdsWithin] with θ k (z : 0 < θ) a g o
  have len m {a : Deg H} (p : Grand.Limit.IsConvex a.1) : Mx.rk (R.on c m a a 1) = Mx.rk (R.act a a 1) :=
    (R.reach_module h c m (s := 1) (.one p)).symm.trans (reach_one.trans (R.dim_module h c m p))
  obtain ⟨t, n, u⟩ := Y.exists_central (Divisors.smul_mem z.le H.2)
  have j : Joins a (a + θ • 𝐡) fun _ => t.1 := ⟨isConvex_of_ample g, isConvex_of_ample ((ample H).up g z), fun _ => mem_step (u := θ • 𝐡) n a⟩
  have l := Mx.rk_mul_le_right (R.on c 0 a (a + θ • 𝐡) fun _ => t.1) (R.on c 0 a a 1)
  rw [R.on_mul h c 0 (.one j.1) j, mul_one, len 0 j.1] at l
  refine ⟨by linarith [k 0 _ _ _ o rfl j (u.map (Y.seq.comp (Pi.constRingHom ..)))], fun m s j u => ?_⟩
  have l := Mx.rk_mul_le_left (R.on c m _ (a + θ • 𝐡) 1) (R.on c m a (a + θ • 𝐡) s)
  rw [R.on_mul h c m j (.one j.2), one_mul, len m j.2] at l
  linarith [k m _ _ s o rfl j u]

abbrev action : Weak.Action (ample H) (emb Y.C (Op (c.Λ m).L)) :=
  have key e {ε : ℝ} (p : 0 < ε) : ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ a, ample H a → a = e ∨ a + θ • 𝐡 = e →
      (R.rows h c m).dim (a + θ • 𝐡) ≤ (R.rows h c m).dim a + ε ∧ (R.rows h c m).Kernels a (θ • 𝐡) ε := by
    filter_upwards [thick.eventually h c e p, self_mem_nhdsWithin] with θ k z a g o
    have up := (ample H).up g z
    simp only [Weak.Rows.Kernels, R.dim_rows h c m g, R.dim_rows h c m up, R.rows_act h c m g up, Weak.Action.rk_map]
    exact (k a g o).imp_right fun k s n u => k m _ ⟨isConvex_of_ample g, isConvex_of_ample up, fun _ => mem_step n a⟩ (u.map (Y.seq.comp (Pi.constRingHom ..)))
  { n := R.n
    R := R.rows h c m
    smul := fun {a b s} g k => by
      by_cases p : ample H a ∧ ample H b; swap; rw [Weak.Rows.off _ _ p, Weak.Rows.off _ _ p, smul_zero]
      rw [R.rows_act h c m p.1 p.2, R.rows_act h c m p.1 p.2]; exact R.cone_smul h c m (isConvex_of_ample p.1) (isConvex_of_ample p.2) k g
    const := fun a x => by
      by_cases g : ample H a; swap; rw [Weak.Rows.off _ _ (g ·.1), Weak.Rows.off _ _ (g ·.1), smul_zero]
      have p := isConvex_of_ample g
      rw [R.rows_act h c m g g, R.rows_act h c m g g]
      refine (congrArg (fun M => (c.mat m M).map R.hide) (R.const (fun _ => x) p)).trans (Matrix.ext fun u v => ?_)
      generalize UltraPower.mk late x = x
      refine (congrArg R.hide ((congrArg (c.loc m) (_root_.map_mul A.ι ..)).trans (_root_.map_mul (h.loc c m) ⟨_, R.isLocal_κ h ⟨_, rfl⟩⟩ ⟨_, R.isLocal (.one p) u v⟩))).trans
        ((_root_.map_mul R.hide ..).trans (congrArg (· * _) ?_))
      change R.hide (c.loc m (A.ι (R.κ (R.j (QuaternionForms.move R.site (mk₃ fun _ => x)))))) = _
      rw [move_mk₃, based.2, h.loc_mk ⟨_, B.mem_seqs.2 fun _ => B.le (based.mem (QuaternionForms.move R.site x))⟩, plain _ _ rfl, map_move R.site (emb Y.C (Op (c.Λ m).L)) (_root_.map_smul _)]
      exact (move_move ..).trans ((move_move ..).trans (congrArg (QuaternionForms.move · _) (Function.Embedding.ext (exists_back (R.site.trans even)).choose_spec.1)))
    upper := fun g p => (key _ p).mono fun _ k => k _ g (.inl rfl)
    lower := fun {a _} g p => ((key a p).and ((ample H).down g)).mono fun _ k => by simpa only [sub_add_cancel] using k.1 _ k.2 (.inr (sub_add_cancel ..)) }

set_option maxHeartbeats 800000 in
theorem generates (diffuse : B.IsDiffuse tripleUltrafilter m (c.ρ m)) (g : ample H a) (cv : Grand.Limit.IsConvex v.1) (l : r < ω)
    (k : ∀ s, Joins a (a + v) s → IsUnit (Y.seq s) → Mx.rk (R.act a a 1) ≤ Mx.rk (R.on c m a (a + v) s) + r) (pos : 0 ≤ ω) :
    (action h thick based plain).Generates a v ω := fun ι _ s N Λ ρ mem n z lt => by
  classical
  have up := (ample H).add g cv
  have p := isConvex_of_ample g; have p' := isConvex_of_ample up
  simp only [R.dim_rows h c m g, R.rows_act h c m g up] at lt ⊢
  have dim := Mx.rk_nonneg (R.act a a 1)
  have ρ0 : 0 < ρ := pos_of_mul_pos_right (lt.trans_le' (by positivity)) z.le
  let M : Matrix _ (ι × _) _ := .of fun k p => A.ι (R.act a (a + v) (fun _ => s p.1) k p.2)
  have loc i j : B.IsLocal (M i j) := R.isLocal ⟨p, p', fun _ => mem_step (mem _) a⟩ _ _
  obtain ⟨Q, T, same, inj⟩ := h.exists_left c m loc
  suffices ∀ᶠ q in tripleUltrafilter, B.Spans m N (Mx.rk (R.act a a 1) * (excess Y.C Λ (.range (Y.fn <| s ·)) ∅ - ρ) - ω) (T.map (B.term q)) by
    obtain ⟨ξ, o, small, large⟩ := diffuse.spans T n this
    refine ⟨ξ, small, large.trans (((congrArg Mx.rk ?_).trans_le (Mx.rk_mul_le_right (Q.map (c.ρ m)) (MulOpposite.op ξ • M.map (c.loc m)))).trans_eq
      ((Weak.Action.rk_map R.hide _).symm.trans (congrArg _ (Matrix.ext fun _ _ => ?_))))⟩
    · rw [Matrix.mul_smul, ← h.map_eq c m loc same]; rfl
    · exact (_root_.map_mul R.hide ..).trans (congrArg _ (R.hide_eq (Weak.lies_of_spare (B.countable.mono Set.subset_union_left) o)))
  have bound : Mx.rk (R.act a a 1) * (excess Y.C Λ (.range (Y.fn <| s ·)) ∅ - ρ) - ω ≤ Mx.rk (R.act a a 1) := by
    nlinarith [excess_le_one (K := Y.C) (Λ := Λ) (S := .range (Y.fn <| s ·)) (T := ∅)]
  generalize eq : Mx.rk (R.act a a 1) * (excess Y.C Λ (.range (Y.fn <| s ·)) ∅ - ρ) - ω = w at bound
  obtain ⟨C, _, _, range⟩ := based.range
  choose U off few worst using fun q => B.exists_worst range R.range_site m N dim bound (T.map (B.term q))
  obtain ⟨θ, y, const, comm, turn⟩ := based.conj (s := fun i _ => s i) (fun (l : _ × _) q => U q l.1 l.2) (fun i => ⟨p, p', fun _ => mem_step (mem i) a⟩) fun l q => ⟨(U q _ _).2, off ..⟩
  obtain ⟨σ, cell, gen, fix, turn⟩ : ∃ σ : _ →+* UltraPower B.E tripleUltrafilter, (∀ x, B.IsLocal x → B.IsLocal (σ x) ∧ c.loc m (σ x) = conjugate (θ.map (c.ρ m).toMonoidHom) (c.loc m x)) ∧
      (∀ x, B.generic tripleUltrafilter (conjugate θ x) = σ (B.generic tripleUltrafilter x)) ∧ M.map σ = M ∧
      ∀ i j, σ (UltraPower.mk tripleUltrafilter (f <| QuaternionForms.move R.site <| y (i, j) ·)) = UltraPower.mk tripleUltrafilter (U · i j |>.1) :=
    ⟨conjugate (θ.map (B.generic tripleUltrafilter).toMonoidHom), fun x l => by
      have t := h.isLocal θ⁻¹.1; have t' := h.isLocal θ.1
      rw [conjugate_apply, conjugate_apply, Units.coe_map_inv, Units.coe_map_inv, Units.coe_map, Units.coe_map]
      exact ⟨h.ring.mul_mem (h.ring.mul_mem t l) t', (_root_.map_mul (h.loc c m) (⟨_, t⟩ * ⟨x, l⟩) ⟨_, t'⟩).trans
        (congrArg₂ (· * ·) ((_root_.map_mul (h.loc c m) ⟨_, t⟩ ⟨x, l⟩).trans (congrArg (· * _) (h.loc_mk θ⁻¹.1))) (h.loc_mk θ.1))⟩, map_conjugate _ θ, Matrix.ext fun k l => (mul_assoc ..).trans ((Units.inv_mul_eq_iff_eq_mul _).2 (comm l.1 k l.2).symm),
      fun i j => (mul_assoc ..).trans ((Units.inv_mul_eq_iff_eq_mul _).2 (turn (i, j)).symm)⟩
  obtain ⟨φ, val⟩ : ∃ φ : Y.C →+* B.consts, ∀ x, (φ x).1 = f (QuaternionForms.move R.site x) := ⟨(f.toRingHom.comp (moveHom R.site)).codRestrict _ fun _ => based.mem _, fun _ => rfl⟩
  have small : ∀ᶠ q in tripleUltrafilter, R.n a * Mx.rk (.of fun i j => y (i, j) q) < Λ * ρ := by
    refine (((tendsto_rk_mk tripleUltrafilter fun i j q => f (QuaternionForms.move R.site (y (i, j) q))).congr fun q =>
      Weak.Action.rk_map (f.toRingHom.comp (moveHom R.site)) (.of fun i j => y (i, j) q)).const_mul _).eventually_lt_const (lt.trans_le' ?_)
    gcongr; rw [← Weak.Action.rk_map σ]
    exact (congrArg Mx.rk (Matrix.ext turn)).trans_le (le_of_tendsto' (tendsto_rk_mk tripleUltrafilter fun i j q => (U q i j).1) few)
  let D (x : ι → Y.C) : Matrix (ι × Fin (R.n a)) (ι × Fin (R.n a)) B.consts := .of fun i j => if i.2 = j.2 then φ (x i.1) else 0
  have solve q : ∃ x : ι → Y.C, excess Y.C Λ (.range (Y.fn <| s ·)) ∅ ≤ ρ + ‖Free.comb (Y.fn <| s ·) x‖ ∧
      (R.n a * Mx.rk (.of fun i j => y (i, j) q) < Λ * ρ → ∀ i l, ∑ j, y (i, j, l) q * x j = 0) := by
    by_cases o : R.n a * Mx.rk (.of fun i j => y (i, j) q) < Λ * ρ
    exacts [(Weak.exists_solution (Y.fn <| s ·) _ z o).imp fun _ k => ⟨k.2, fun _ => k.1⟩,
      (Weak.exists_solution (Y.fn <| s ·) (0 : Matrix Unit (ι × Fin 0) _) (ρ := ρ) z (by simpa using mul_pos z ρ0)).imp fun _ k => ⟨k.2, (absurd · o)⟩]
  choose x big zero using solve
  obtain ⟨u, j, fn, act⟩ := R.exists_comb p p' (fun i => mem_step (mem i) a) x
  let E : Matrix _ _ (B.seqs I) := .of fun i j => ⟨fun q => D (x q) i j, B.mem_seqs.2 fun q => B.le (D (x q) i j).2⟩
  have prod i j : (M * E.map (B.generic tripleUltrafilter)) i j = A.ι (R.act a (a + v) u i j.2) := by
    rw [mul_apply, Fintype.sum_prod_type, act, Matrix.sum_apply, map_sum]
    refine sum_congr rfl fun l _ => (Fintype.sum_eq_single j.2 fun _ n => by simp [E, D, n, ← Pi.zero_def]).trans ?_
    rw [Matrix.smul_apply, op_smul_eq_mul, _root_.map_mul, move_mk₃, based.2]; simp [M, E, D, val]
  have low : Mx.rk (R.on c m a (a + v) u) ≤ Mx.rk ((M * E.map (B.generic tripleUltrafilter)).map (c.loc m)) := by
    obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty ι
    · refine le_trans (Mx.rk_eq_zero.2 (Matrix.ext fun _ _ => ?_)).le (Mx.rk_nonneg _)
      rw [on, act, Fintype.sum_empty]; exact (congrArg (c.loc m) (_root_.map_zero A.ι)).trans (h.loc c m).map_zero
    · refine le_trans (le_of_eq (congrArg Mx.rk (Matrix.ext fun k l => ?_))) (Mx.rk_submatrix_le ((M * E.map (B.generic tripleUltrafilter)).map (c.loc m)) id fun l : Fin (R.n a) => (i, l))
      rw [submatrix_apply, map_apply, prod]; rfl
  obtain ⟨V, term⟩ : ∃ V : Matrix _ _ (B.seqs I), ∀ i j, (V i j).1 = (U · i j |>.1) := ⟨.of fun i j => ⟨(U · i j), B.mem_seqs.2 fun q => B.le (U q i j).2⟩, fun _ _ => rfl⟩
  have null : V.map (B.generic tripleUltrafilter) * (E.map (B.generic tripleUltrafilter)).map σ = 0 := Matrix.ext fun i l => by
    simp only [mul_apply, map_apply, Ground.generic_apply, term, ← turn, ← _root_.map_mul, ← map_sum]
    refine (congrArg σ ((UltraPower.mk_eq_zero _).2 (tendsto_const_nhds.congr' (small.mono fun q o => ?_)))).trans σ.map_zero
    have := congrArg (B.consts.subtype.comp φ) (zero q o i l.2)
    simp only [map_sum, _root_.map_mul, _root_.map_zero, RingHom.comp_apply, Subring.subtype_apply] at this
    simp [E, D, Fintype.sum_prod_type, ← val, apply_ite Subtype.val, this]
  refine (diffuse.eventually (M := T * ((1 - V) * E.map (conjugate θ))) (ω := w) ?_).mono fun q k =>
    worst q ((D (x q)).map (⟨_, (const q).2⟩ * · * ⟨_, (const q).1⟩)) fun K _ r e => (k r e).trans_eq ?last
  case last =>
    rw [RingHom.coe_comp, ← Matrix.map_map, Matrix.map_mul (f := B.term q)]
    simp only [← RingHom.mapMatrix_apply, _root_.map_mul, _root_.map_sub, _root_.map_one]
    rw [show (B.term q).mapMatrix V = (Subring.inclusion B.le).mapMatrix (U q) from Matrix.ext fun i j => Subtype.ext (congrFun (term i j) q)]; rfl
  replace cell i l := cell _ ((prod i l).symm ▸ R.isLocal j _ _ : B.IsLocal ((M * E.map (B.generic tripleUltrafilter)) i l))
  rw [h.map_eq c m (Q := Q) (x := (M * E.map (B.generic tripleUltrafilter)).map σ) (cell · · |>.1) (by
    rw [one_sub_mul, Matrix.map_mul, Matrix.map_sub _ (_root_.map_sub _), Matrix.map_mul, show (E.map (conjugate θ)).map (B.generic tripleUltrafilter) = (E.map (B.generic tripleUltrafilter)).map σ from
      Matrix.ext fun _ _ => gen _, null, sub_zero, same, Matrix.map_mul, fix, Matrix.mul_assoc]),
    show ((M * E.map (B.generic tripleUltrafilter)).map σ).map (c.loc m) = ((M * E.map (B.generic tripleUltrafilter)).map (c.loc m)).map (conjugate (θ.map (c.ρ m).toMonoidHom)) from Matrix.ext (cell · · |>.2)]
  generalize (M * E.map (B.generic tripleUltrafilter)).map (c.loc m) = Z at low
  linarith [Mx.rk_sylvester (Q.map (c.ρ m)) (Z.map (conjugate (θ.map (c.ρ m).toMonoidHom))), Weak.Action.rk_map (conjugate (θ.map (c.ρ m).toMonoidHom)) Z,
    R.le_rk h c m j cv (fun q => sub_le_iff_le_add'.2 (fn q ▸ big q)) k]

theorem fits (diffuse : B.IsDiffuse tripleUltrafilter m (c.ρ m)) {Z : X.Over} [Consts Z.C (Op (c.Λ m).L)] (U : Weak.Under (Op (c.Λ m).L) Z Y) (C : Weak.Conversion Z (Op (c.Λ m).L)) :
    C.Fits ((action h thick based plain).restrict U) := ⟨fun {a ε} g p => Eventually.frequently <| by
  filter_upwards [thick.eventually h c a (half_pos p), (ample H).down g, self_mem_nhdsWithin] with θ k low z
  exact ((generates h thick based plain diffuse low (v := θ • 𝐡) (Divisors.smul_mem (le_of_lt z) H.2) (half_lt_self p) ((k _ low (.inr (sub_add_cancel ..))).2 m) p.le).restrict U).map _⟩

theorem cut (V : c.Cover) (plain : V.cell.IsEven f m) : Weak.Cut (action h thick based plain) ((V.piece m).map od) (moveHom inward) (R.rows h c m) := by
  obtain ⟨lies, top, bot⟩ := V.lies m
  obtain ⟨back, rest⟩ := (exists_back (R.site.trans even)).choose_spec
  have hide {x : Op (c.Λ m).L} (l : Lies (.range odd) x) := R.hide_eq (l.mono Set.subset_union_left)
  have loc {a b : Deg H} {s} (g : ample H a ∧ ample H b) (k : s ∈ Y.all.sec ↑(b - a)) i j := V.loc (R.isLocal (s := fun _ => s) ⟨isConvex_of_ample g.1, isConvex_of_ample g.2, fun _ => k⟩ i j) m
  have apart {x : Op (c.Λ m).L} (l : Lies (.range odd) x) a : od x ⫫ (R.rows h V.cell m).act a a 1 := by
    refine hide l ▸ (lies_move _ l).apart (y := fun i j => (R.rows h V.cell m).act a a 1 i j) (lies_pi.2 fun i => lies_pi.2 fun j => ?_)
      ((Set.disjoint_image_iff (exists_back (R.site.trans even)).choose.injective).2 disjoint_halves.symm)
    by_cases g : ample H a; swap; rw [Weak.Rows.off _ _ (g ·.1)]; exact .of_fixed smul_zero
    obtain ⟨y, -, e⟩ := R.one i j (isConvex_of_ample g)
    obtain ⟨u, q, k⟩ := R.κ_mem y
    rw [R.rows_act h _ m g g]
    exact lies_move _ (show Lies _ (V.cell.loc m (A.ι (R.act a a 1 i j))) by rw [← e, q, h.loc_mk ⟨u, B.mem_seqs.2 fun q => B.le (k q)⟩]; exact V.cell.const m k)
  refine ⟨isConvex_of_ample, ⟨fun _ => lies_range_odd_oddEmbedding _, lies_range_odd_oddEmbedding _, lies_range_odd_oddEmbedding _⟩, fun a => ⟨apart top a, apart bot a⟩, fun a b s k i j => ?_, fun {a b s} k => ?_, fun i j x => ?_,
    fun l => (lies_move inward l).mono (by rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩; simp)⟩
  · by_cases g : ample H a ∧ ample H b; swap; rw [Weak.Rows.off _ _ g]; simp [Weak.Piece.Keeps]
    rw [show (action h thick based plain).R.act a b s = _ from R.rows_act h V.cell m g.1 g.2]
    exact (loc g k i j).1.imp (fun k => by simpa only [_root_.map_mul, hide top] using! map_dvd R.hide k) fun k => by simpa only [_root_.map_mul, hide bot] using! map_dvd R.hide k
  · by_cases g : ample H a ∧ ample H b; swap; rw [Weak.Rows.off _ _ g, Weak.Rows.off _ _ g, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _)]
    rw [show (action h thick based plain).R.act a b s = _ from R.rows_act h V.cell m g.1 g.2, R.rows_act h c m g.1 g.2]
    refine Matrix.ext fun i j => .trans ?_ ((congrArg R.hide (loc g k i j).2).trans ((move_move ..).trans ((congrArg (QuaternionForms.move · _) (Function.Embedding.ext fun t => ?_)).trans (move_move ..).symm)))
    · simp only [Weak.Piece.sum_apply, map_sum, _root_.map_mul, hide (lies _).1, hide (lies _).2]; rfl
    rw [Function.Embedding.trans_apply, Function.Embedding.trans_apply]
    obtain ⟨t, rfl⟩ | y := em (∃ u, R.site.trans even u = t)
    · rw [back, inward_even, ← back]; simp
    rw [rest t y, inward_odd, rest]
    obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := TestsBoundedBy.even_or_odd t; exacts [by simpa using y, by simp]
  rw [Weak.Piece.map_p, Weak.Piece.map_q, ← _root_.map_mul]
  refine ((lies_move odd (V.units m i j)).apart (lies_move inward (Nominal.lies x)) (Set.disjoint_left.2 ?_)).commute
  rintro _ ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, rfl⟩ ⟨t, -, e⟩
  obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := TestsBoundedBy.even_or_odd t; simp at e
  obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := TestsBoundedBy.even_or_odd t <;> simp at e

end Inner

end FormsAsCovers.Summit.Prime
