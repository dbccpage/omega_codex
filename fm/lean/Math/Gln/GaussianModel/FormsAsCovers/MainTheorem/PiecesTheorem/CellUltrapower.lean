import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitsOfFractions
import Gln.GaussianModel.AllRanks.Variety.Ultrapowers
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Converse.Main

noncomputable section

namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Labels Lin.Sub Filter Topology Maass
open GaussianFoundations.TestsBoundedBy (even odd spare)
open UltraPower (mk tendsto_rank)

local notation "late" => hyperfilter ℕ

section
variable {L : Lin} [Tensor L] [Complete L] [Products L] {ι : Type} [Finite ι] {T : Set Site}

theorem exists_isLUB (s : Set (L.Sub Unit)) : ∃ X, IsLUB s X := by
  classical
  obtain ⟨X, h⟩ := Flag.exists_lub fun Y : s => Y.1
  exact ⟨X, fun Y m => ge_of_tendsto h ((eventually_ge_atTop {⟨Y, m⟩}).mono fun _ l => Finset.le_sup (f := Subtype.val) (Finset.singleton_subset_iff.1 l)),
    fun _ u => le_of_tendsto' h fun _ => Finset.sup_le fun Y _ => u Y.2⟩

theorem dist_range_le (a b : Op L) : dist a.range b.range ≤ 2 * ‖a - b‖ := by
  have h (a b : Op L) : exc a.range b.range ≤ ‖a - b‖ := by
    have : a.range ⊔ b.range ≤ (a - b).range ⊔ b.range := sup_le (fun v m =>
      let ⟨u, e⟩ := Op.mem_range.1 m; mem_sup.2 ⟨fun _ => (a - b) u, Op.mem_range.2 ⟨u, rfl⟩, fun _ => b u, Op.mem_range.2 ⟨u, rfl⟩, by ext; simpa⟩) le_sup_right
    rw [exc]; linarith [rk_mono this, rk_sup_le (a - b).range b.range, Op.rk_range (x := a - b)]
  linarith [h a b, h b a, norm_sub_rev a b, dist_eq_excess_add_excess a.range b.range]

theorem keeps_ker {a x : Op L} : Keeps a x.ker ↔ ∃ z, x * a = z * x := by
  obtain ⟨y, e⟩ := OpField.regular x
  simp only [keeps_iff, Op.mem_ker]
  refine ⟨fun h => ⟨x * a * y, Op.ext fun v => ?_⟩, fun ⟨z, e⟩ v n => by simpa [n] using congr($e v)⟩
  simpa [sub_eq_zero] using h (v - y (x v)) (by simpa [sub_eq_zero] using congr($e v).symm)

omit [Complete L] [Products L] in
theorem on_even_iff (c : T.Countable) {X : L.Sub ι} : On (.range odd ∪ even '' T) X ↔ ∀ g : Laurent.Sym, (∀ s ∈ T, g s = s) → perm (spare g) X = X := by
  refine ⟨fun o g f => On.fixed o (by rintro _ (⟨s, rfl⟩ | ⟨s, m, rfl⟩) <;> simp_all), fun h => ?_⟩
  obtain ⟨U, cU, fix⟩ := Sited.exists_fixed X
  have k := cU.preimage even.injective
  obtain ⟨b, d⟩ := Site.exists_disjoint (k.mono (Set.sdiff_subset (t := T))) (c.union k)
  obtain ⟨g, u, v⟩ := Site.exists_glue₂ c (k.mono (Set.sdiff_subset (t := T))) 1 b Set.disjoint_sdiff_right (by simpa using d.mono_left Set.subset_union_left)
  have o : On U X := ⟨U, le_rfl, cU, fix⟩
  refine On.mono (On.inter o (h g u ▸ On.image o (spare g))) ?_
  rintro _ ⟨m, s, n, rfl⟩
  obtain ⟨s | s, rfl⟩ := TestsBoundedBy.halves.surjective s
  · change spare g (even s) ∈ _ at m ⊢
    rw [TestsBoundedBy.spare_even] at m ⊢
    by_cases t : s ∈ T
    exacts [.inr ⟨s, t, congrArg _ (u s t).symm⟩, (Set.disjoint_left.1 d (.inr m) ⟨s, ⟨n, t⟩, (v s ⟨n, t⟩).symm⟩).elim]
  · exact .inl ⟨s, (TestsBoundedBy.spare_odd g s).symm⟩

end

variable {B : Ground} {I I' J ι κ : Type} [Finite ι] [Finite κ] {𝒰 : Ultrafilter I} {𝒮 : Ultrafilter J} {T U : Set Site}

namespace Ground

theorem tendsto_depth (m) (a : I → B.E) : Tendsto (fun i => B.depth m (a i)) 𝒰 (𝓝 (B.rank 𝒰 m a)) :=
  tendsto_nhds_limUnder <| ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds' (𝒰.map _) <|
    mem_map.2 <| univ_mem' fun _ => ⟨(B.depth_mem ..).1, (B.depth_mem ..).2.trans (rank_le_one _)⟩).imp fun _ => And.right

@[simps] def copy (g : Laurent.Sym) (a : B.seqs I) : B.seqs I := ⟨g • a.1, B.mem_seqs.2 fun i => B.smul_mem g (B.mem_seqs.1 a.2 i)⟩

@[simp] theorem copy_inv (g) (a : B.seqs I) : copy g (copy g⁻¹ a) = a := Subtype.ext (smul_inv_smul ..)

section
variable {L L' : Type} [OpField L] [OpField L'] {k m : ℕ} {ρ : B.seqs I →+* L} {𝒱 : J → Ultrafilter I}

structure IsCopy (T : L →+* L') : Prop where
  smul (g : Laurent.Sym) (x) : T (spare g • x) = spare g • T x
  even {x} : Lies (.range even) x → Lies (.range even) (T x)

theorem isCopy (f : L →ₒ L') : IsCopy f.toRingHom := ⟨fun _ => f.map_smul' _, f.lies_iff.2⟩

theorem IsDiffuse.map (h : B.IsDiffuse 𝒰 m ρ) {T : L →+* L'} (t : IsCopy T) : B.IsDiffuse 𝒰 m (T.comp ρ) :=
  ⟨fun g _ _ e => (congrArg T (h.smul g e)).trans (t.smul ..), fun k => t.even (h.const k), fun a => (rank_hom T _).trans (h.rank a), fun a _ _ p k =>
    let ⟨ξ, o, s, r⟩ := h.spans a p k
    ⟨T ξ, fun g f => by rw [← t.smul, o g f], by rwa [rank_hom], r.trans_eq ((QuaternionForms.Mx.rk_map (φ := T) (rank_hom T) _).symm.trans (congrArg _ (Matrix.ext fun _ _ => map_mul T ..)))⟩⟩

theorem IsCovered.map (h : B.IsCovered 𝒰 k m ρ) {T : L →+* L'} (t : IsCopy T) : B.IsCovered 𝒰 k m (T.comp ρ) :=
  let ⟨_, _, u, v, _, l, d, o, e⟩ := h; ⟨_, _, T ∘ u, T ∘ v, _, l, d.map t, fun g l => by simp [← t.smul, o g l], fun a => by simp [e]⟩

theorem IsCovered.compress (h : B.IsCovered 𝒰 k m ρ) {n N : ℕ} (le : n ≤ N) {ρ' : B.seqs I →+* L} {p q : Fin n → L} (odd : ∀ (g : Laurent.Sym) l, spare g • p l = p l ∧ spare g • q l = q l)
    (f : ∀ a, ρ' a = ∑ l, p l * ρ a * q l) : B.IsCovered 𝒰 (N * k) m ρ' :=
  let ⟨ν, _, u, v, _, l, d, o, e⟩ := h
  ⟨Fin n × ν, inferInstance, fun l => p l.1 * u l.2, fun l => v l.2 * q l.1, _, by simpa using Nat.mul_le_mul le l, d, fun g l => by simp [o g, odd g],
    fun a => by simp [e, f, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul, mul_assoc]⟩

theorem tendsto_bind (m) (a : I → B.E) : Tendsto (fun j => B.rank (𝒱 j) m a) 𝒮 (𝓝 (B.rank (𝒮.bind 𝒱) m a)) :=
  (closed_nhds_basis _).tendsto_right_iff.2 fun _ o => (eventually_bind.1 ((B.tendsto_depth m a).eventually_mem o.1)).mono fun _ => o.2.mem_of_tendsto (B.tendsto_depth m _)

theorem IsDiffuse.bind [Countable J] {ρ : J → B.seqs I →+* L} (h : ∀ j, B.IsDiffuse (𝒱 j) m (ρ j)) : B.IsDiffuse (𝒮.bind 𝒱) m ((UltraPower.mk 𝒮).comp (RingHom.pi ρ)) where
  smul g _ _ e := .trans (congrArg (UltraPower.mk 𝒮) (funext fun j => (h j).smul g e)) (UltraPower.smul_mk ..).symm
  const k := UltraPower.lies_mk 𝒮 fun j => (h j).const k
  rank a := tendsto_nhds_unique (tendsto_rank 𝒮 _) ((B.tendsto_bind m a.1).congr fun j => ((h j).rank a).symm)
  spans a _ _ p k := by
    obtain ⟨ξ, h⟩ := ((eventually_bind.1 k).mono fun j => (h j).spans a p).choice
    refine ⟨UltraPower.mk 𝒮 ξ, fun g k => ?_, le_of_tendsto ((tendsto_rank 𝒮 ξ).const_mul _) (h.mono fun _ h => h.2.1),
      (ge_of_tendsto (Grand.Variety.tendsto_rk_mk 𝒮 fun i j n => ρ n (a i j) * ξ n) (h.mono fun _ h => h.2.2)).trans_eq (congrArg _ (Matrix.ext fun _ _ => map_mul (UltraPower.mk 𝒮) ..))⟩
    rw [UltraPower.smul_mk, ← sub_eq_zero, ← map_sub, UltraPower.mk_eq_zero]
    exact tendsto_const_nhds.congr' (h.mono fun n h => by simp [h.1 g k])

end

@[simps] def Cell.change (c : B.Cell 𝒰) {Λ : ℕ → Values} {T : ∀ m, Op (c.Λ m).L →+* Op (Λ m).L} (t : ∀ m, IsCopy (T m)) : B.Cell 𝒰 :=
  ⟨Λ, fun m => (T m).comp (c.ρ m), fun m g _ _ e => (congrArg (T m) (c.smul m g e)).trans ((t m).smul ..), fun m _ k => (t m).even (c.const m k),
    by simpa only [RingHom.comp_apply, rank_hom] using c.below, c.covered.imp fun _ k m => (k m).map (t m)⟩

variable [Countable I] [Countable J] [Countable I']

variable (B) in
def move {π : I → J} (h : 𝒰.map π = 𝒮) (γ : I → B.G) : UltraPower B.E 𝒮 →ₒ UltraPower B.E 𝒰 := (exists_ultraMap h (B.act <| γ ·)).choose

@[simp] theorem move_mk {π : I → J} (h : 𝒰.map π = 𝒮) (γ a) : B.move h γ (UltraPower.mk 𝒮 a) = UltraPower.mk 𝒰 fun i => B.act (γ i) (a (π i)) :=
  (exists_ultraMap h _).choose_spec a

variable (B 𝒰) in
def SplitsAt : Prop := ∀ x : UltraPower B.E 𝒰, (∃ e : B.seqs I, x * UltraPower.mk 𝒰 e.1 = 0 ∧ ‖1 - UltraPower.mk 𝒰 e.1‖ ≤ ‖x‖) ∧
  ∃ e : B.seqs I, UltraPower.mk 𝒰 e.1 * x = 0 ∧ ‖1 - UltraPower.mk 𝒰 e.1‖ ≤ ‖x‖

theorem Splits.at (h : B.Splits) {f : I → ℕ} (t : Tendsto f 𝒰 atTop) : B.SplitsAt 𝒰 := fun x => by
  obtain ⟨x, rfl⟩ := UltraPower.mk_surjective 𝒰 x
  replace t := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp t
  have k i := h (x i) _ (f i).one_div_pos_of_nat
  constructor <;> [choose e m z l using fun i => (k i).1; choose e m z l using fun i => (k i).2] <;>
    exact ⟨⟨e, B.mem_seqs.2 m⟩, by rw [← map_mul, UltraPower.mk_eq_zero]; exact squeeze_zero_norm z t,
      by rw [← (UltraPower.mk 𝒰).map_one, ← map_sub, ← add_zero ‖UltraPower.mk 𝒰 x‖]; exact le_of_tendsto_of_tendsto' (tendsto_rank 𝒰 (1 - e)) ((tendsto_rank 𝒰 x).add t) l⟩

namespace Tame
variable (A : B.Tame 𝒰)

def pairs : Subring (Op A.L × B.seqs I) := (A.ι.toRingHom.comp (.fst ..)).eqLocus ((UltraPower.mk 𝒰).comp ((Subring.subtype _).comp (.snd ..)))

theorem hasRatios : HasRatios ((RingHom.fst ..).comp A.pairs.subtype) := fun x ε pos => by
  obtain ⟨p, p', q, h, k⟩ := A.ratio x pos
  choose a m e using h
  exact ⟨⟨(p, ⟨_, m p (by simp)⟩), e ..⟩, ⟨(p', ⟨_, m p' (by simp)⟩), e ..⟩, ⟨(q, ⟨_, m q (by simp)⟩), e ..⟩, k⟩

theorem hom_ext {R : Type} [OpField R] (φ ψ : Op A.L →+* R) (h : ∀ x (a : B.seqs I), A.ι x = UltraPower.mk 𝒰 a.1 → φ x = ψ x) : ∀ x, φ x = ψ x :=
  A.hasRatios.hom_ext fun a => h _ a.1.2 a.2

end Tame

namespace Cell
variable (c : B.Cell 𝒰) (A : B.Tame 𝒰)

abbrev L : Lin := FieldUltraproduct late fun m => (c.Λ m).L

def op : B.seqs I →+* Op c.L := ultralimitOperator.comp (RingHom.pi c.ρ)

omit [Countable I] in
theorem op_apply (a) : c.op a = ultralimitOperator (c.ρ · a) := rfl

theorem exists_below : ∃ r > 0, ∀ m a, ‖c.ρ m a‖ ≤ r * ‖UltraPower.mk 𝒰 a.1‖ ∧ 1 - ‖c.ρ m a‖ ≤ r * (1 - B.rank 𝒰 m a) := by
  obtain ⟨r, h⟩ := c.below
  refine ⟨max r 1, by positivity, fun m a => ?_⟩
  have t := B.tendsto_depth (𝒰 := 𝒰) m a
  have l := le_of_tendsto_of_tendsto' t (tendsto_rank 𝒰 a.1) fun _ => (B.depth_mem ..).2
  exact ⟨(h m a).1.trans (mul_le_mul (le_max_left ..) l (ge_of_tendsto' t fun _ => (B.depth_mem ..).1) (by positivity)),
    (h m a).2.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (sub_nonneg.2 (l.trans (rank_le_one _))))⟩

theorem ρ_congr {a b : B.seqs I} (e : UltraPower.mk 𝒰 a.1 = UltraPower.mk 𝒰 b.1) (m) : c.ρ m a = c.ρ m b := by
  obtain ⟨r, -, h⟩ := c.exists_below
  simpa [e, sub_eq_zero] using (h m (a - b)).1

theorem exists_act : ∃ φ : Op A.L →+* Op c.L, ∀ ⦃x⦄ ⦃a : B.seqs I⦄, A.ι x = UltraPower.mk 𝒰 a.1 → φ x = c.op a := by
  obtain ⟨r, pos, h⟩ := c.exists_below
  refine (A.hasRatios.exists_hom (r := c.op.comp ((RingHom.snd ..).comp A.pairs.subtype)) pos fun ⟨(x, a), e⟩ => ?_).imp fun φ k x a e => k ⟨(x, a), e⟩
  replace e : A.ι x = UltraPower.mk 𝒰 a.1 := e
  have t := tendsto_norm_ultralimitOperator (c.ρ · a)
  exact ⟨le_of_tendsto' t fun m => by simpa [← e] using (h m a).1, le_of_tendsto_of_tendsto' (t.const_sub 1) (((A.deep a.2 e).const_sub 1).const_mul r) fun m => (h m a).2⟩

def act : Op A.L →+* Op c.L := (c.exists_act A).choose

variable {A} in
theorem act_eq {x} {a : B.seqs I} (e : A.ι x = UltraPower.mk 𝒰 a.1) : c.act A x = c.op a := (c.exists_act A).choose_spec e

theorem act_smul (g : Laurent.Sym) : ∀ x, c.act A (g • x) = spare g • c.act A x :=
  A.hom_ext ((c.act A).comp (MulSemiringAction.toRingHom _ _ g)) ((MulSemiringAction.toRingHom _ _ (spare g)).comp (c.act A)) fun x a e => by
    change c.act A (g • x) = spare g • c.act A x
    rw [c.act_eq e, c.act_eq (a := copy g a) (by rw [map_smul, e, UltraPower.smul_mk]; rfl), op_apply, op_apply, smul_ultralimitOperator]
    exact congrArg _ (funext fun m => c.smul m g rfl)

theorem isLUB_space (x m) : IsLUB {X | ∃ a : B.seqs I, x * UltraPower.mk 𝒰 a.1 = 0 ∧ (c.ρ m a).range = X} (c.space x m) := Classical.epsilon_spec (exists_isLUB _)

variable {c} {x y : UltraPower B.E 𝒰}

theorem space_le {m X} : c.space x m ≤ X ↔ ∀ a : B.seqs I, x * UltraPower.mk 𝒰 a.1 = 0 → (c.ρ m a).range ≤ X :=
  (isLUB_le_iff (c.isLUB_space x m)).trans ⟨fun h a e => h ⟨a, e, rfl⟩, fun h _ ⟨a, e, k⟩ => k ▸ h a e⟩

theorem keeps_space {a : B.seqs I} (e : x * UltraPower.mk 𝒰 a.1 = y * x) (m) : Keeps (c.ρ m a) (c.space x m) := img_le_iff.2 <| space_le.2 fun b z => by
  rw [← img_le_iff, ← img_top, ← img_mul, img_top, ← map_mul]
  exact space_le.1 le_rfl _ (by rw [Subring.coe_mul, map_mul, ← mul_assoc, e, mul_assoc, z, mul_zero])

theorem isSub_space (k : T.Countable) (l : Lies T x) : c.IsSub T (c.space x) where
  lies m := (on_even_iff k).2 fun g f => (eq_of_le_of_rk_le (space_le.2 fun a e => by
    rw [c.smul m g (a := copy g⁻¹ a) (smul_inv_smul ..).symm, Op.range_smul]
    refine (perm _).mono (space_le.1 le_rfl _ ((smul_eq_zero_iff_eq g).1 ?_))
    simpa [smul_mul', l.fixed f]) (by simp)).symm
  keeps m a o v h := keeps_space (Apart.commute ⟨T, l, UltraPower.lies_mk 𝒰 (lies_pi.1 o)⟩) m (mem_img.2 ⟨v (), h, rfl⟩)

theorem space_twist (γ) : (c.twist γ).space x = c.space (B.move 𝒰.map_id γ x) := funext fun m => eq_of_forall_ge_iff fun X => by
  have s : Function.Surjective (B.conj γ) := fun a => ⟨B.conj γ⁻¹ a, by ext; simp [← B.act_mul, B.act_one]⟩
  refine space_le.trans (Iff.trans (forall_congr' fun a => imp_congr_left ?_) ((space_le (c := c)).trans s.forall).symm)
  rw [← norm_eq_zero, ← norm_eq_zero, ← (B.move 𝒰.map_id γ).norm_map']; simp

theorem limit_space (s : B.SplitsAt 𝒰) (x) : limit (c.space (A.ι x)) = (c.act A x).ker := by
  obtain ⟨r, pos, h⟩ := c.exists_below
  have small a : ‖c.op a‖ ≤ r * ‖UltraPower.mk 𝒰 a.1‖ := le_of_tendsto' (tendsto_norm_ultralimitOperator _) fun m => (h m a).1
  have unit (e : B.seqs I) {y} (l : ‖1 - UltraPower.mk 𝒰 e.1‖ ≤ ‖A.ι y‖) {ε} (k : ‖y‖ ≤ ε) : ‖c.op e - 1‖ ≤ r * ε := by
    rw [norm_sub_rev]; grw [← k, ← A.ι.norm_map' y]; simpa using (small (1 - e)).trans (mul_le_mul_of_nonneg_left (by simpa using l) pos.le)
  obtain ⟨f, -, e⟩ := exists_idem x.ker
  have z : x * f = 0 := Op.ext fun v => Op.mem_ker.1 (e ▸ Op.mem_range.2 ⟨v, rfl⟩ : (fun _ => f v) ∈ x.ker)
  have k : (c.act A x).ker = (c.act A f).range := (eq_of_le_of_rk_le (fun v m => by
    obtain ⟨u, e⟩ := Op.mem_range.1 m; simpa [← e] using congr(c.act A $z u)) (by simpa [rank_hom] using (congrArg rk e).ge)).symm
  refine eq_of_forall_dist_le fun δ d => ?_
  obtain ⟨ε, ep, less⟩ := exists_pos_mul_lt d (20 * (r + 1))
  obtain ⟨_, p, q, int, big, -, near⟩ := A.ratio x ep
  obtain ⟨p', _, q', int', big', near', -⟩ := A.ratio f ep
  obtain ⟨a, m, pa⟩ := int p (by simp); obtain ⟨a', m', pa'⟩ := int' p' (by simp)
  obtain ⟨u, zu, lu⟩ := (s (A.ι (q * x - p))).2
  obtain ⟨v, zv, lv⟩ := (s (A.ι (f * q' - p'))).1
  simp only [map_sub, map_mul, mul_sub, sub_mul, sub_eq_zero] at zu zv
  have lo : (c.act A p' * c.op v).range ≤ limit (c.space (A.ι x)) := by
    rw [c.act_eq (a := ⟨a', m'⟩) pa', ← map_mul, op_apply, range_ultralimitOperator]
    refine ultralimit_mono₄ (.of_forall fun _ => space_le.1 le_rfl _ ?_)
    rw [Subring.coe_mul, map_mul, ← pa', ← zv, ← mul_assoc, ← mul_assoc, ← map_mul, z]; simp
  have hi : limit (c.space (A.ι x)) ≤ (c.op u * c.act A p).ker := by
    rw [c.act_eq (a := ⟨a, m⟩) pa, ← map_mul, op_apply, ← pre_bot, ← ultralimit_bot, pre_ultralimitOperator]
    refine ultralimit_mono₄ (.of_forall fun n => space_le.2 fun b k => ?_)
    rw [← img_le_iff, ← img_top, ← img_mul, ← map_mul, c.ρ_congr (b := 0) (by simp only [Subring.coe_mul, map_mul, ← pa, ← zu]; simp [mul_assoc, k])]; simp
  replace lu := unit u lu near; replace lv := unit v lv near'
  have n₁ : ‖c.act A (q * x) - c.op u * c.act A p‖ ≤ ε + r * ε := by
    rw [show _ - c.op u * c.act A p = c.act A (q * x - p) - (c.op u - 1) * c.act A p by rw [map_sub]; noncomm_ring]; grw [norm_sub_le, rank_mul_le_left, rank_hom, near, lu]
  have n₂ : ‖c.act A (f * q') - c.act A p' * c.op v‖ ≤ ε + r * ε := by
    rw [show _ - c.act A p' * c.op v = c.act A (f * q' - p') - c.act A p' * (c.op v - 1) by rw [map_sub]; noncomm_ring]; grw [norm_sub_le, rank_mul_le_right, rank_hom, near', lv]
  have sub : (c.act A (f * q')).range ≤ (c.act A f).range := by rw [map_mul, ← img_top, img_mul, ← img_top]; exact img_mono le_top
  have := dist_triangle4 (c.act A f).range (c.act A (f * q')).range (c.act A p' * c.op v).range (limit (c.space (A.ι x)))
  grw [dist_range_le (c.act A (f * q')), n₂, dist_of_le lo, dist_comm _ (c.act A (f * q')).range, dist_of_le sub, rk_mono hi] at this
  replace e := congrArg rk e
  replace n₁ := (norm_sub_norm_le ..).trans n₁; replace n₂ := (norm_sub_norm_le ..).trans n₂
  simp only [Op.rk_range, Op.rk_ker, rank_hom] at this e n₁ n₂
  rw [k, dist_comm]; linarith [rank_sylvester q x, rank_sylvester f q', mul_pos pos ep]

theorem exists_power (c : B.Cell 𝒰) (𝒮 : Ultrafilter J) (pair : J → I → I') :
    ∃ c' : B.Cell (𝒮.bind fun j => 𝒰.map (pair j)), ∀ m, ∃ f : UltraPower (Op (c.Λ m).L) 𝒮 →ₒ Op (c'.Λ m).L,
      ∀ a, c'.ρ m a = f (UltraPower.mk 𝒮 fun j => c.ρ m (B.pull (pair j) a)) := by
  let ρ m := (toOp _).toRingHom.comp ((UltraPower.mk 𝒮).comp (RingHom.pi fun j => (c.ρ m).comp (B.pull (pair j))))
  have e m a : ρ m a = toOp _ (UltraPower.mk 𝒮 fun j => c.ρ m (B.pull (pair j) a)) := rfl
  have t m a : Tendsto (fun j => ‖c.ρ m (B.pull (pair j) a)‖) 𝒮 (𝓝 ‖ρ m a‖) := by simpa [e] using tendsto_rank ..
  refine ⟨⟨fun m => ⟨lin (UltraPower (Op (c.Λ m).L) 𝒮)⟩, ρ, fun m g a b h => ?_, fun m a h => ?_, c.below.imp fun r h m a => ?_, c.covered.imp fun k h m =>
    let ⟨_, _, u, v, _, l, d, o, e⟩ := h m; let f := (toOp _).comp (UltraPower.diag 𝒮 : Op (c.Λ m).L →ₒ _)
    ⟨_, _, f ∘ u, f ∘ v, _, l, (IsDiffuse.bind fun j => d.along (π := pair j) rfl).map (isCopy (toOp _)), fun g l => by simp only [Function.comp, ← map_smul, o g l, and_self], fun a => by
      change toOp _ (UltraPower.mk 𝒮 _) = ∑ l, toOp _ (UltraPower.mk 𝒮 _) * toOp _ (UltraPower.mk 𝒮 _) * toOp _ (UltraPower.mk 𝒮 _)
      simp only [← map_mul, ← map_sum]; congr 2 with j : 1; simp [e]⟩⟩, fun m => ⟨_, e m⟩⟩
  · rw [e, e, ← map_smul, UltraPower.smul_mk]; congr 2 with j : 1
    exact c.smul m g (funext fun _ => congrFun h _)
  · exact (toOp _).lies_iff.2 (UltraPower.lies_mk 𝒮 fun j => c.const m (a := B.pull (pair j) a) fun _ => h _)
  have k : Tendsto (fun j => B.rank 𝒰 m (B.pull (pair j) a)) 𝒮 (𝓝 (B.rank (𝒮.bind fun j => 𝒰.map (pair j)) m a)) :=
    (closed_nhds_basis _).tendsto_right_iff.2 fun s o => (eventually_bind.1 ((B.tendsto_depth m a.1).eventually_mem o.1)).mono fun j =>
      o.2.mem_of_tendsto (B.tendsto_depth m _)
  exact ⟨le_of_tendsto_of_tendsto' (t m a) (k.const_mul r) fun _ => (h ..).1,
    le_of_tendsto_of_tendsto' ((t m a).const_sub 1) ((k.const_sub 1).const_mul r) fun _ => (h ..).2⟩

end Cell
end Ground
end FormsAsCovers.Summit.Prime
