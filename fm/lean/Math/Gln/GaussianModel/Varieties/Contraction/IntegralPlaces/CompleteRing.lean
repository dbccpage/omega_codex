import Gln.GaussianModel.Varieties.Contraction.IntegralPlaces.Frames
import Gln.GaussianModel.Varieties.Contraction.IntegralPlaces.Completion
import Gln.GaussianModel.Varieties.Pascal.Main
import Gln.GaussianModel.Varieties.MarkedSpace.Defs

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Integral
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Laurent Filter Setting Ground Matrix RamanujanBound Topology
open Maass.Adic (Admissible)
open RankTwoForms.Planes (Width Adm Entries)
open scoped Kronecker
variable [Ground] {v : L.Place} {D : ℕ}

def asOp : L.Map Unit Unit ≃+* Op L := ⟨⟨fun f => MulOpposite.unop (toMap.symm f), asMap, fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩
@[simp] theorem asMap_asOp (f) : asMap (asOp f) = f := rfl
theorem graph_asOp (f) : (asOp f).graph = f.graph := (graph_asMap _).symm

theorem _root_.GaussianVarieties.Ground.ActsAt.mem {O} (h : ActsAt v O) {Q} (𝔉 : RankTwoForms.Planes.Frame matrices Q) {a} (k : Entries Adm a) (m : ∀ i p q, a i p q ∈ O) : asOp (𝔉.act a) ∈ integralOperators₂ v :=
  let ⟨_, e⟩ := h 𝔉 k.transpose (.of_forall fun _ _ _ => m ..)
  .of_pol (let ⟨_, _, s⟩ := matrices.exists_size k; (𝔉.mor_act s).bundle_graph₃) (Maass.Reduction.ValuationRanks.Valuations.HasValue.pol_eq e)

omit [Ground] in
theorem exists_smul {R : Type} [OpField R] (e : Site ↪ Site) (x : R) : ∃ g : Laurent.Sym, copyAlong e x = g • x :=
  let ⟨_, c, l⟩ := Laurent.exists_lies x; (Site.exists_extend c e.injective.injOn).imp fun _ => copyAlong_eq l

omit [Ground] in
theorem copy_copy {R : Type} [OpField R] (e f : Site ↪ Site) (x : R) : copyAlong f (copyAlong e x) = copyAlong (e.trans f) x := by
  obtain ⟨S, c, l⟩ := Laurent.exists_lies x
  obtain ⟨g, a⟩ := Site.exists_extend c e.injective.injOn; obtain ⟨h, b⟩ := Site.exists_extend (c.image g) f.injective.injOn
  rw [copyAlong_eq l a, copyAlong_eq (l.image g) b, smul_smul, copyAlong_eq (g := h * g) l (e := e.trans f) fun s m => by rw [Equiv.Perm.mul_apply, b _ ⟨s, m, rfl⟩, a s m]; rfl]

def copy (e : Site ↪ Site) : integralOperators₂ v →ₐ[Qbar] integralOperators₂ v :=
  ⟨(copyAlong e).restrict _ _ fun x m => (exists_smul e x).choose_spec ▸ smul_mem _ m, fun c => Subtype.ext (copyAlong_algebraMap c)⟩

theorem coe_copy (e) (x : integralOperators₂ v) : (copy e x).1 = copyAlong e x.1 := rfl

namespace Word
variable (W V : Word)

def small : Subring (∀ i, Matrix (W.w i) (W.w i) ℤ) := .comap (.pi fun i => (Int.castRingHom ℚ).mapMatrix.comp (Pi.evalRingHom _ i))
  { carrier := {a | Admissible a}, mul_mem' a b := a.mul b W.poly, one_mem' := .one, add_mem' := .add, zero_mem' := .of_zero_one (by simp), neg_mem' := .neg }

theorem mem_small {a} : a ∈ W.small ↔ ∃ C, ∀ᶠ i in τ.𝒰, ∀ p q, |(a i p q : ℝ)| ≤ Real.exp (C * τ.N i) :=
  ⟨fun ⟨C, h⟩ => ⟨C none, h.mono fun i h p q => by simpa [Spot.abs] using h none p q⟩,
    fun ⟨C, h⟩ => (Maass.Adic.Below.of_isIntegral (C := C) (h.mono fun i h p q => ⟨isIntegral_intCast _, by simpa using h p q⟩)).admissible⟩

def op (a : W.small) : Op L := asOp (matrices.rat.act (W.chart.kernel fun i => (a.1 i).map Int.cast))

variable {W} in
theorem act_eq {a : ∀ i, Matrix _ _ ℤ} {b : ∀ i, Matrix _ _ ℚ} (h : ∀ i p q, a i p q = b i p q) :
    matrices.rat.act (W.chart.kernel fun i => (a i).map Int.cast) = matrices.rat.act (W.chart.kernel b) := congrArg (fun a => matrices.rat.act (W.chart.kernel a)) (funext₃ h)

theorem lies (a) : Lies W.chart.sites (W.op a) := by rw [Op.lies_iff, op, graph_asOp]; exact matrices.rat.on_act W.chart a.2

@[simp] theorem op_one : W.op 1 = 1 := by simp only [op, OneMemClass.coe_one, Pi.one_apply, Matrix.map_one, Int.cast_zero, Int.cast_one, W.full, _root_.map_one]

variable {W V} in
def tens (a : W.small) (b : V.small) : (W.mul V).small := ⟨fun i => a.1 i ⊗ₖ b.1 i, (Admissible.kronecker a.2 b.2).congr (.of_forall fun _ => by ext; simp)⟩

theorem op_tens (a : W.small) (b : V.small) : (W.mul V).op (tens a b) = W.op a * copyAlong (onSites (skip W.n) (.refl _)) (V.op b) := by
  rw [copyAlong_eq (V.lies b) (W.far_eq V)]
  rw [show W.far V • V.op b = asOp (matrices.rat.act ((V.chart.move (W.far V)).kernel fun i => (b.1 i).map Int.cast)) from Op.graph_inj.1 ?_]
  · exact congrArg asOp (.symm ((matrices.rat.act_tens _ _ (W.disjoint V) a.2 b.2).symm.trans (by exact (act_eq (W := W.mul V) (a := (tens a b).1) fun _ _ _ => Int.cast_mul ..).symm)))
  rw [Op.graph_smul, op, graph_asOp, graph_asOp]; exact matrices.rat.perm_act _ _ b.2

theorem op_mem (h : ActsAt v (away D)) (a) : W.op a ∈ integralOperators₂ v := by
  let V := W.mul (letter (.N τ))
  let Q : Width τ := (fun p => ⟨_, fun i => (τ.N_pos i).trans_le (p i), V.poly, tendsto_atTop_mono p τ.tendsto_N⟩) fun i =>
    (Fintype.card_fin _).ge.trans (Fintype.card_le_of_injective _ (Prod.mk_right_injective (W.head fun s => ⟨0, s.1.pos i⟩)))
  let e (i) := (Fintype.equivFin (V.w i)).symm
  have k (a : ∀ i, Matrix _ _ ℚ) : ((V.chart.comap (e · |>.toEmbedding)).kernel fun i => (a i).submatrix (e i) (e i)) = V.chart.kernel a :=
    Maass.Chart.kernel_eq (e ·) (fun _ _ _ _ _ => .rfl) (fun _ _ _ => rfl) (by simp)
  obtain ⟨F, c⟩ := RankTwoForms.Planes.Frame.exists_of_chart (W := matrices) (Q := Q) (V.chart.comap (e · |>.toEmbedding)) (by simpa [← k] using V.full)
  have adm := Admissible.submatrix (tens a 1 : V.small).2 (e ·) (e ·)
  have := h.mem F (.of_admissible (Rat.castHom _) adm) (by simp)
  rw [F.act_eq _ adm, c, k] at this
  simpa [op_tens, V] using show V.op (tens a 1) ∈ _ from this

def hom (h : ActsAt v (away D)) : W.small →+* integralOperators₂ v := .codRestrict (.mk' ⟨⟨W.op, W.op_one⟩, fun a b =>
  congrArg asOp ((act_eq (by simp [Matrix.mul_apply])).trans (matrices.rat.act_mul _ a.2 b.2))⟩ fun a b =>
  congrArg asOp ((act_eq (by simp)).trans (matrices.rat.act_add _ a.2 b.2))) _ (W.op_mem h)

theorem frame_mul {O : Type} [Ring O] [Algebra Qbar O] (f g : O →ₐ[Qbar] O) : (W.frame f).mul (V.frame g) = (W.mul V).frame (f.comp g) := by
  simp only [frame, Contract.Frame.mul]; congr 1
  ext i x s : 3; exact congrArg (β := Fin (s.1 i)) (fun j => x (s.1, j)) (show s.2 + V.n s.1 + W.n s.1 = s.2 + (W.n s.1 + V.n s.1) by omega)

theorem ker_mul {O A : Type} [Ring O] [Algebra Qbar O] [Zero A] (f g : O →ₐ[Qbar] O) (a : ∀ i, Matrix _ _ A) :
    ((W.frame f).mul (V.frame g)).ker a = ((W.mul V).frame (.id _ Qbar)).ker a := show _ = ((W.mul V).frame (f.comp g)).ker a by congr 1; exact frame_mul ..

theorem op_congr {W V : Word} {a : W.small} {b : V.small} (h : (W.frame (.id _ Qbar)).ker a.1 = (V.frame (.id _ Qbar)).ker b.1) : W.op a = V.op b := by
  have k (W V : Word) (a : W.small) : (((W.mul V).frame (.id _ Qbar)).ker fun i => ((tens a 1).1 i).map Int.cast) = fun i x y => ((W.frame (.id _ Qbar)).ker a.1 i x y : ℚ) := by
    rw [← Contract.Frame.ker_kronecker (W.frame (.id _ Qbar)) (V.frame (.id _ Qbar)), ker_mul]; ext; simp only [Contract.Frame.ker]; split_ifs <;> rfl
  simpa [op_tens] using show (W.mul V).op (tens a 1) = (V.mul W).op (tens b 1) from
    congrArg (asOp <| matrices.rat.act ·) (kernel_eq (funext fun _ => add_comm ..) (by rw [k, k, h]))

end Word

theorem tail_pure {x : Op L} (h : ∀ g : Laurent.Sym, g • x = x) (t) : tail (im (asMap x)) v t = 0 ∨ tail (im (asMap x)) v t = 1 :=
  IsIdempotentElem.iff_eq_zero_or_one.1 ((tail_sup (apart_im (Op.apart_iff.1 (.of_fixed h)) ..) v t).symm.trans (congrArg (tail · v t) (sup_idem _)))

theorem tail_pow {x} (m : x ∈ integralOperators₂ v) (h : ∀ g : Laurent.Sym, g • x = x) {t : ℝ} (p : 0 ≤ t) (n : ℕ) : tail (im (asMap (x ^ (n + 1)))) v ((n + 1) * t) = tail (im (asMap x)) v t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have k := tail_im_mul (s := (n + 1) * t) (pow_mem m (n + 1)) m (Op.apart_iff.1 (.symm (.of_fixed h))) (by positivity) p
    rw [ih, ← pow_succ, ← add_one_mul, ← Nat.cast_succ n] at k
    obtain e | e := tail_pure (v := v) h t <;> rw [e] at k ⊢
    exacts [by simpa using k, (tail_le_one ..).antisymm (by simpa using k.1)]

structure Root (D : ℕ) (v : L.Place) where
  m : τ → ℕ
  pos (i) : 0 < m i
  le : ∃ C, ∀ᶠ i in τ.𝒰, m i ≤ Real.exp (C * τ.N i)
  coprime (i) : D.Coprime (m i)
  acts : ActsAt v (away D)
  zero : 0 < tail (im (Pascal.num matrices (m ·))) v 0
  finite : ∃ t ≥ 0, tail (im (Pascal.num matrices (m ·))) v t < 1

namespace Root
variable (ρ : Root D v)

theorem adm : Adm fun i => (ρ.m i : Qbar) := let ⟨C, h⟩ := ρ.le; by simpa using Adm.int (n := (ρ.m ·)) (C := C) (by simpa using h)

def π : integralOperators₂ v := ⟨asOp (Pascal.num matrices (ρ.m ·)), ρ.acts.mem _ (Pascal.entries_smul ρ.adm) (by simp [Matrix.one_apply, apply_ite (· ∈ away D)])⟩

theorem fixed (g : Laurent.Sym) : g • ρ.π.1 = ρ.π := (Op.lies_iff.2 (graph_asOp _ ▸ RankTwoForms.Planes.Frame.on_scalar _ ρ.adm)).fixed (by simp)
theorem indep (n : ℕ) (x : Op L) : Indep (ρ.π.1 ^ n).graph x.graph := Op.apart_iff.1 (.of_fixed (by simp [fixed]))
@[simp] theorem copy_π (e) : copy e ρ.π = ρ.π := Subtype.ext ((exists_smul ..).choose_spec.trans (ρ.fixed _))

theorem pure (t) : tail (im (asMap ρ.π.1)) v t = 0 ∨ tail (im (asMap ρ.π.1)) v t = 1 := tail_pure ρ.fixed t

theorem bijective : Function.Bijective (asMap ρ.π.1) := by
  suffices Function.Surjective (asMap ρ.π.1) from ⟨(Lin.Map.injective_iff_surjective _ rfl).2 this, this⟩
  refine (Lin.Map.surjective_iff _).2 ((Pascal.eq_bot_or_top (Class.HasMap.image (RankTwoForms.Planes.Frame.on_scalar _ ρ.adm) (Class.top _))).resolve_left fun z => ?_)
  obtain ⟨t, -, l⟩ := ρ.finite
  refine l.not_ge ((corank_le_tail (im (asMap ρ.π.1)) v t).trans_eq' ?_)
  rw [sheafCorank_unit, im, Hom.map_map, Sheaf.sat_sheaf ρ.π.2.bdl, ← Lin.Sub.relImage_top, ← Lin.Map.image, show (asMap ρ.π.1).image ⊤ = ⊥ from z, rk_bot, sub_zero]

instance : IsCentral ρ.π := ⟨fun x => Subtype.ext (Op.tensor (Op.apart_iff.2 (pow_one ρ.π.1 ▸ ρ.indep 1 x.1))).1, fun x y e => Subtype.ext <| Op.ext fun u =>
  congrFun (ρ.bijective.1 (a₁ := fun _ => x.1 u) (a₂ := fun _ => y.1 u) (funext fun _ => congr(($e).1 u))) ()⟩

theorem dvd {t} (p : 0 ≤ t) (l : tail (im (asMap ρ.π.1)) v t < 1) {x : integralOperators₂ v} (h : tail (im (asMap x.1)) v t = 1) : ρ.π ∣ x := by
  let y := asOp (Lin.Map.inv _ ρ.bijective * asMap x.1)
  have e : ρ.π * y = x := (congrArg asOp (Lin.Map.ext (by simp [-asMap_apply]) : asMap ρ.π.1 * (Lin.Map.inv _ ρ.bijective * asMap x.1) = asMap x.1) :)
  exact ⟨⟨y, mem_of_tail (bdl_graph_of_mem_ints ρ.π.2) (graph_asOp _ ▸ (ρ.π.2.bdl.inv _).comp x.2.bdl) (ρ.indep 1 _) p ((ρ.pure t).resolve_right l.ne) (e ▸ h)⟩, Subtype.ext e.symm⟩

theorem exists_order : ∃ δ > 0, ∀ n : ℕ, 1 ≤ tail (im (asMap (ρ.π.1 ^ (n + 1)))) v ((n + 1) * δ) :=
  let ⟨δ, p, l⟩ := exists_lt_tail ρ.zero; ⟨δ, p, fun n => ((tail_pow ρ.π.2 ρ.fixed p.le n).trans ((ρ.pure δ).resolve_left l.ne')).ge⟩

abbrev O := Hat Qbar ρ.π

def move (f : Slot ↪ Slot) (g : Site ↪ Site) : ρ.O →ₐ[Qbar] ρ.O := Hat.map _ (ρ.copy_π (onSites f g))
@[simp] theorem move_of (f g x) : ρ.move f g (Hat.of x) = Hat.of (copy (onSites f g) x) := rfl

theorem move_move (f g f' g' x) : ρ.move f' g' (ρ.move f g x) = ρ.move (f.trans f') (g.trans g') x := by
  simpa using Hat.hom_ext (a := 1) (f := (ρ.move f' g').comp (ρ.move f g)) (g := ρ.move (f.trans f') (g.trans g')) (by simp) (by simp) (fun x => by
    rw [one_mul, mul_one]; simp only [AlgHom.comp_apply, move_of]; congr 1; ext1; simp only [coe_copy, copy_copy]; congr 2
    exact DFunLike.ext _ _ (sites.surjective.forall.2 (by simp))) x

theorem move_refl (x) : ρ.move (.refl _) (.refl _) x = x := by
  simpa using Hat.hom_ext (a := 1) (f := ρ.move (.refl _) (.refl _)) (g := .id _ _) (by simp) rfl (fun x => by
    rw [one_mul, mul_one]; rw [move_of, AlgHom.id_apply]; congr 1; ext1
    rw [coe_copy, copyAlong_eq (g := 1) (Nominal.lies x.1) (sites.surjective.forall.2 (by simp)), one_smul]) x

variable {A : Type} [CommRing A] [IsLocalization.Away (D : ℤ) A] {W V : Word} {k : ℕ}

instance (i) : NeZero (ρ.m i) := ⟨(ρ.pos i).ne'⟩

def res (k : ℕ) (i) : A →+* ZMod (ρ.m i ^ k) := IsLocalization.Away.lift (D : ℤ) (g := Int.castRingHom _) (by simpa using (ZMod.isUnit_iff_coprime ..).2 ((ρ.coprime i).pow_right k))

def Stands (k : ℕ) (a : ∀ i, Matrix (W.w i) (W.w i) A) (b : W.small) : Prop := ∀ᶠ i in τ.𝒰, ∀ p q, ρ.res k i (a i p q) = b.1 i p q

def rep (k : ℕ) (a : ∀ i, Matrix (W.w i) (W.w i) A) : W.small := ⟨fun i p q => (ρ.res k i (a i p q)).val, let ⟨C, h⟩ := ρ.le
  W.mem_small.2 ⟨k * C, h.mono fun i h p q => by grw [Int.cast_natCast, Nat.abs_cast, ZMod.val_le, Nat.cast_pow, h, mul_assoc, Real.exp_nat_mul]⟩⟩

theorem stands {j} (l : k ≤ j) (a : ∀ i, Matrix (W.w i) (W.w i) A) : ρ.Stands k a (ρ.rep j a) := .of_forall fun i p q => by
  rw [IsLocalization.ringHom_ext (.powers (D : ℤ)) (j := ρ.res (A := A) k i) (k := (ZMod.castHom (pow_dvd_pow _ l) _).comp (ρ.res j i)) (Subsingleton.elim ..)]; simp [rep]

theorem exists_scalar (W : Word) : ∃ c : W.small, (∀ i, c.1 i = ρ.m i) ∧ W.hom ρ.acts c = ρ.π := by
  let c (W : Word) : W.small := ⟨fun i => ρ.m i, W.mem_small.2 (ρ.le.imp fun _ h => h.mono fun i h p q => h.trans' (by rw [Matrix.natCast_apply]; split_ifs <;> simp))⟩
  refine ⟨c W, fun _ => rfl, Subtype.ext ((Word.op_congr (a := c W) (b := c (.letter (.N τ))) (Contract.Frame.ker_diagonal ..)).trans (congrArg asOp (a₂ := Pascal.num ..) ?_))⟩
  refine (((baseFrame (.N τ)).move _).act_eq (Rat.castHom _) (c (.letter (.N τ))).2).symm.trans (.trans (congrArg _ ?_) (RankTwoForms.Planes.Frame.scalar_eq _ _ ρ.adm))
  ext; simp [c, Matrix.one_apply, Matrix.natCast_apply, apply_ite Rat.cast]

variable {ρ} in
theorem Stands.dvd {a : ∀ i, Matrix (W.w i) (W.w i) A} {b b'} (h : ρ.Stands k a b) (h' : ρ.Stands k a b') : ρ.π ^ k ∣ W.hom ρ.acts b - W.hom ρ.acts b' := by
  obtain ⟨c, e, p⟩ := ρ.exists_scalar W
  let d : W.small := ⟨fun i p q => (b - b').1 i p q / ρ.m i ^ k, 
    W.mem_small.2 ((W.mem_small.1 (b - b').2).imp fun _ h => h.mono fun _ h p q => (h p q).trans' (mod_cast Int.abs_ediv_le_abs ..))⟩
  refine ⟨W.hom ρ.acts d, ?_⟩
  rw [← p, ← map_pow, ← map_mul, ← map_sub]
  refine Subtype.ext (congrArg asOp (matrices.rat.act_congr _ (b - b').2 (c ^ k * d).2 ((h.and h').mono fun i h => congrArg (Matrix.map · (Int.cast : ℤ → ℚ)) (show (b - b').1 i = (c ^ k * d).1 i from ?_))))
  change _ = c.1 i ^ k * _
  rw [e, ← Nat.cast_pow, ← nsmul_eq_mul]; ext p q
  exact (Int.mul_ediv_cancel' ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 ((h.2 p q).symm.trans (h.1 p q)))).symm

def seq (W : Word) (a : ∀ i, Matrix (W.w i) (W.w i) A) : cauchy Qbar ρ.π := ⟨fun k => W.hom ρ.acts (ρ.rep k a), fun _ _ l => (ρ.stands l a).dvd (ρ.stands le_rfl a)⟩

def mat (W : Word) (a : ∀ i, Matrix (W.w i) (W.w i) A) : ρ.O := Hat.mk (ρ.seq W a)

theorem mat_eq {a : ∀ i, Matrix (W.w i) (W.w i) A} (x : cauchy Qbar ρ.π) (b : ℕ → W.small) (h : ∀ k, ρ.Stands k a (b k)) (e : ∀ k, W.hom ρ.acts (b k) = x.1 k) : ρ.mat W a = Hat.mk x :=
  Hat.mk_eq.2 fun k => e k ▸ (ρ.stands le_rfl a).dvd (h k)

abbrev frame (W : Word) := W.frame (ρ.move (skip W.n) (.refl _))

theorem frame_one : ρ.frame .one = .one := by simp only [frame, Word.frame, Contract.Frame.one]; congr; exact AlgHom.ext ρ.move_refl

theorem frame_mul (W V) : (ρ.frame W).mul (ρ.frame V) = ρ.frame (W.mul V) := by
  exact (Word.frame_mul ..).trans (congrArg _ (AlgHom.ext fun x => (ρ.move_move ..).trans (by congr 2; ext1; simp; omega)))

def act (K : ∀ i, Config i → Config i → A) : ρ.O := Classical.epsilon fun y => ∃ W a, (ρ.frame W).ker a = K ∧ ρ.mat W a = y

theorem act_ker (W) (a : ∀ i, Matrix _ _ A) : ρ.act ((ρ.frame W).ker a) = ρ.mat W a := by
  obtain ⟨V, b, k, e⟩ := Classical.epsilon_spec (p := fun y => ∃ V b, (ρ.frame V).ker b = (ρ.frame W).ker a ∧ ρ.mat V b = y) ⟨_, W, a, rfl, rfl⟩
  refine e.symm.trans (congrArg Hat.mk (Subtype.ext (funext fun n => Subtype.ext (Word.op_congr (funext₃ fun i x y => ?_)))))
  simpa only [Contract.Frame.ker, apply_ite fun x => ((ρ.res n i x).val : ℤ), map_zero, ZMod.val_zero] using! congrArg (fun x => ((ρ.res n i x).val : ℤ)) (congrFun₃ k i x y)

open GaussianCohomology.Angles.Exact (halves) in
abbrev toLocal (A : Type) [CommRing A] [IsLocalization.Away (D : ℤ) A] : Contract.Local A where
  I := τ
  filter := τ.𝒰
  Ω := Config
  O := ρ.O
  frames := .range ρ.frame
  one_mem := ⟨_, ρ.frame_one⟩
  mul_mem := by rintro _ _ ⟨W, rfl⟩ ⟨V, rfl⟩; exact ⟨_, (ρ.frame_mul W V).symm⟩
  act := ρ.act
  act_one := by
    rintro _ ⟨W, rfl⟩; rw [act_ker]
    exact ρ.mat_eq 1 1 (fun _ => .of_forall (by simp [Matrix.one_apply])) fun _ => _root_.map_one _
  act_add := by
    rintro _ ⟨W, rfl⟩ a b; simp only [act_ker]
    exact ρ.mat_eq (ρ.seq W a + ρ.seq W b) (fun k => ρ.rep k a + ρ.rep k b) (fun _ => .of_forall (by simp [rep])) fun _ => map_add ..
  act_mul := by
    rintro _ ⟨W, rfl⟩ a b; simp only [act_ker]
    exact ρ.mat_eq (ρ.seq W a * ρ.seq W b) (fun k => ρ.rep k a * ρ.rep k b) (fun _ => .of_forall (by simp [Matrix.mul_apply]; simp [rep])) fun _ => map_mul ..
  act_congr := by
    rintro _ ⟨W, rfl⟩ a b h; simp only [act_ker]
    exact ρ.mat_eq _ (ρ.rep · b) (fun _ => h.mono (by simp +contextual [rep])) fun _ => rfl
  act_shift := by
    rintro _ ⟨W, rfl⟩ a; rw [act_ker]
    refine Hat.hom_ext (by simp) (by simp) fun x => congrArg Hat.mk (Subtype.ext (funext fun k => Subtype.ext ?_))
    refine ((W.lies (ρ.rep k a)).apart (lies_copyAlong _ x.1) (Set.disjoint_right.2 ?_)).commute
    rintro _ ⟨s, rfl⟩ m
    obtain ⟨_, _, _, _, _, e⟩ := W.mem.1 m
    obtain ⟨⟨_, _⟩ | _, rfl⟩ := sites.surjective s <;> simp at e; grind
  shift_act := by
    rintro _ _ ⟨W, rfl⟩ ⟨V, rfl⟩ a
    rw [Word.ker_mul, act_ker]; erw [ρ.act_ker (W.mul V)]
    exact .symm (ρ.mat_eq _ (Word.tens 1 <| ρ.rep · a) (fun _ => .of_forall (by simp [rep, Word.tens, Matrix.one_apply, apply_ite (ρ.res _ _)])) fun _ =>
      Subtype.ext ((Word.op_tens ..).trans (by rw [Word.op_one, one_mul]; rfl)))
  spare := ρ.move (.refl _) (.trans .inl halves.toEmbedding)
  spare_act := by
    rintro _ ⟨W, rfl⟩ a; rw [act_ker]
    refine congrArg Hat.mk (Subtype.ext (funext fun k => Subtype.ext ((copyAlong_eq (g := 1) (W.lies (ρ.rep k a)) fun s m => ?_).trans (one_smul ..))))
    obtain ⟨_, _, _, _, _, rfl⟩ := W.mem.1 m; simp
  spare_shift := by rintro _ ⟨W, rfl⟩ x; simp only [move_move]; congr 2

end Root
end GaussianVarieties.Integral
