import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.TwistedBaseChange
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.Matrices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Flat.Main

noncomputable section
namespace FormsAsCovers.Summit.Transport
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Matrix Tests.Filtration
open Summit.Model (dim reach limitMatrix Matrices)
open Summit.Model.Over hiding IsOver loss thin
open Summit.Model.Matrices (glue)
open scoped ENNReal

local notation "I" => ℕ × ℕ × ℕ

variable {P ι κ α β : Type} [Divisors P] [Fintype α] [Fintype β] {d n₀ : ℕ} {X : Summit.Model P d} {Y Y' Y'' : X.Over} {H : (convex P).Convex} {M : Y.Mod H}
  {a b c : Deg H} {D D' : P → ℝ} {ε δ : ℝ}

theorem combs_le {B : Set Y.Ring} (h : B ⊆ Y.all.sec D) : combs B ≤ Y.all.sec D := (AddSubgroup.closure_le _).2 <| by
  rintro _ ⟨b, m, c, rfl⟩; simpa using Y.all.mul (h m) (Y.const_mem_sec c)

namespace Ultra
variable {𝒰 : Ultrafilter ι} {𝒱 : Ultrafilter κ} {M' : Y'.Mod H} {M'' : Y''.Mod H} (L : Ultra n₀ 𝒰 M M')

theorem one (p : 0 ≤ (b - a).1) : L.lim a b (fun _ => mul M a b 1) = mul M' a b 1 := by
  have (Y : X.Over) : fixed Y 1 = 1 := funext fun _ => by simp [fixed]
  simpa only [AddChar.map_zero_eq_one, this] using L.scalar (a := a) (b := b) (φ := 0) fun q => (map_zero _).trans_le (p q)

protected theorem id (a) : L.lim a a (fun _ => 𝟙 _) = 𝟙 _ := by simpa [Summit.Model.Over.mul, of_one, GrMod.act_one] using L.one (a := a) (b := a) (by simp)

def iso (e : ι → (M.obj a ≅ M.obj b)) : M'.obj a ≅ M'.obj b :=
  ⟨L.lim a b fun q => (e q).hom, L.lim b a fun q => (e q).inv, by simp [← L.comp, L.id], by simp [← L.comp, L.id]⟩

variable (N : κ → Ultra n₀ 𝒰 M M') (L : Ultra n₀ 𝒱 M' M'')

def trans : Ultra n₀ (𝒱.bind fun k => 𝒰.map (k, ·)) M M'' where
  lim a b := .mk' (fun u => L.lim a b fun k => (N k).lim a b fun q => u (k, q)) fun _ _ => .trans (congrArg _ (funext fun k => map_add ((N k).lim a b) ..)) (map_add ..)
  comp _ _ := by simp [(N _).comp, L.comp]
  rank u := tendsto_nhds.2 fun _ o m => mem_bind'.2 <| ((L.rank fun k j i => (N k).lim _ _ fun q => u (k, q) j i).eventually (o.mem_nhds m)).mono fun k m =>
    (N k).rank (fun q => u (k, q)) (o.mem_nhds m)
  scalar l := (congrArg (L.lim _ _) (funext fun k => (N k).scalar l)).trans (L.scalar l)
  hom f := by
    choose g e using fun k => (N k).hom fun q => f (k, q)
    simpa [e] using L.hom g
  twist f := by
    choose g e using fun k => (N k).twist fun q => f (k, q)
    exact (L.twist g).imp fun _ h a => (h a).trans (congrArg (L.lim _ _) (funext (e · a)))

variable {N L} in
theorem Spans.trans {S B} {C : κ → ι → Set Y.Ring} (h : L.Spans D S B) (k : ∀ q, (N q).Spans D' (combs (B q)) (C q)) (l : D ≤ D') : (trans N L).Spans D' S fun q => C q.1 q.2 := by
  refine ⟨fun q => (k q.1).mem q.2, fun m => ?_⟩
  obtain ⟨t, m, e⟩ := h.out m
  choose s n f using fun q => (k q).out (m q)
  refine ⟨fun q => s q.1 q.2, fun _ => n _ _, fun a b p => ?_⟩
  obtain ⟨τ, e⟩ := e a b (l.trans p)
  choose σ f using fun q => f q a b p
  exact ⟨τ ≪≫ L.iso σ, fun i => by rw [Iso.trans_hom, ← Category.assoc, e]; exact (L.comp ..).symm.trans (congrArg (L.lim a b) (funext (f · i)))⟩

end Ultra

theorem exists_fraction (big : X.IsBig H) {s} (m : s ∈ Y.wideSec D) (p : 0 < δ) :
    ∃ τ β : I → Y.Ring, (∀ q, τ q ∈ Y.all.sec (δ • H.1)) ∧ (∀ q, β q ∈ Y.all.sec (D + δ • H.1)) ∧ IsUnit (Y.seq τ) ∧ s * Y.seq τ = Y.seq β := by
  have {D t} (f : Y.NearSection₂ H D t) : ∃ t' : I → Y.Ring, (∀ q, t' q ∈ Y.all.sec (D + δ • H.1)) ∧ Y.seq t' = Y.seq t :=
    let ⟨θ, f⟩ := Eventually.exists f
    ⟨fun q => if θ.1 q ≤ δ then t q else 0, fun q => by
      dsimp only; split; exacts [Y.sec_le (add_le_add le_rfl (smul_le_smul_of_nonneg_right ‹_› big.nonneg)) (f q), zero_mem _],
      mk₃_eq_iff.2 (tendsto_const_nhds.congr' ((θ.2.2.eventually_le_const p).mono fun q l => by simp [l]))⟩
  obtain ⟨τ, den, t, f, e⟩ := exists_den big m
  obtain ⟨⟨σ, a, x⟩, β, b, y⟩ := And.intro (this den.1) (this f)
  exact ⟨σ, β, by simpa using a, b, x ▸ den.2, by rw [x, y, e]⟩

theorem sub_lower_self (a : Deg H) (θ : ℝ) : (a - lower a θ).1 = θ • H.1 := by rw [sub_lower, sub_self]; exact zero_add _

variable (L : Flat fun _ => M)

theorem rk_act_one (a) : Mx.rk (L.limit.act a a 1) = dim M a := (L.dim_mod a).symm.trans (tendsto_nhds_unique (L.tendsto_dim a) tendsto_const_nhds)

theorem rk_act_mul {s t} (m : s ∈ Y.wideSec ↑(b - a)) (n : t ∈ Y.wideSec ↑(c - b)) : Mx.rk (L.limit.act a c (t * s)) ≤ Mx.rk (L.limit.act b c t) := by
  grw [← L.limit.mul m n, Mx.rk_mul_le_left]

variable (big : X.IsBig H) (thick : AreUniformlyThick tripleUltrafilter.toFilter fun _ => M)

include big thick in
theorem exists_onto (a) (p : 0 < ε) : ∃ δ > 0, ∀ θ ∈ Set.Ioc 0 δ, dim M (lower a θ) ≤ dim M a + ε ∧
    ∀ s ∈ Y.wideSec (θ • H.1), 1 - δ ≤ ‖s‖ → dim M a ≤ Mx.rk (L.limit.act (lower a θ) a s) + ε := by
  obtain ⟨δ, z, h⟩ := thick a ε p
  obtain ⟨q, h⟩ := h.exists
  simp only [loss_eq (L.finite q _) (L.finite q _)] at h
  refine ⟨_, half_pos z, fun θ ⟨l, u⟩ => ⟨?_, fun s m n => ?_⟩⟩
  · linarith [h θ ⟨l, by linarith⟩ 1 (Y.all.one (big.smul l).nonneg) (by simp [z.le]), Summit.Model.reach_le_right (a := lower a θ) (s := 1) (L.finite q a)]
  obtain ⟨τ, β, x, y, unit, e⟩ := exists_fraction big m (half_pos z)
  rw [← add_smul] at y
  grw [← rk_act_mul L (a := lower a (θ + δ / 2)) (b := lower a θ) (c := a) (wideSec_mono (le_of_eq (by change _ = a.1 - θ • H.1 - (a.1 - (θ + δ / 2) • H.1); module)) ((NearSection₂.of_mem big x).mem big (big.smul (half_pos z)).convex))
    (sub_lower_self a θ ▸ m), e]
  refine ge_of_tendsto ((L.tendsto_reach (sub_lower_self a _ ▸ y)).add_const ε) ?_
  filter_upwards [(tendsto_mk₃ (Y.fn <| β ·)).eventually_const_le (u := 1 - δ) (show _ < ‖Y.seq β‖ by rw [← e, rank_mul_unit unit]; linarith)] with q k
  linarith [h (θ + δ / 2) ⟨by linarith, by linarith⟩ _ (y q) k, Summit.Model.reach_le_left (b := a) (s := β q) (L.finite q (lower a (θ + δ / 2)))]

def limMap (u : I → (M.obj a ⟶ M.obj b)) := limitMatrix fun q => (L.of q).mat (u q)

theorem limMap_comp (u : I → (M.obj a ⟶ M.obj b)) (v : I → (M.obj b ⟶ M.obj c)) : limMap L (fun q => u q ≫ v q) = limMap L v * limMap L u := by
  simp only [limMap, Matrices.IsMatrixModel.mat_comp, Summit.Model.limitMatrix_mul₂]

theorem limMap_mul {s : I → Y.Ring} (m : ∀ q, s q ∈ Y.all.sec ↑(b - a)) : limMap L (fun q => mul M a b (s q)) = L.limit.act a b (Y.seq s) :=
  (congrArg limitMatrix (funext fun q => (L.of q).mat_act (m q))).trans (L.act_seq m).symm

theorem limMap_id (a) : limMap L (fun _ => 𝟙 (M.obj a)) = L.limit.act a a 1 := by
  simpa [Summit.Model.Over.mul, of_one, GrMod.act_one] using limMap_mul L (s := 1) fun _ => Y.all.one_mem_sub a

include big thick in
theorem limMap_hom {t : Deg H → Deg H} (deg : ∀ a b, t b - t a = b - a) (f : I → ∀ a, M.obj a ⟶ M.obj (t a))
    (hom : ∀ q a b x, M.act a b x ≫ f q b = f q a ≫ M.act (t a) (t b) x) {s} (m : s ∈ Y.wideSec ↑(b - a)) :
    limMap L (f · b) * L.limit.act a b s = L.limit.act (t a) (t b) s * limMap L (f · a) := by
  have comm {a b : Deg H} {s : I → Y.Ring} (m : ∀ q, s q ∈ Y.all.sec ↑(b - a)) :
      limMap L (f · b) * L.limit.act a b (Y.seq s) = L.limit.act (t a) (t b) (Y.seq s) * limMap L (f · a) := by
    rw [← limMap_mul L m, ← limMap_mul L ((deg a b).symm ▸ m), ← limMap_comp, ← limMap_comp]; simp only [Summit.Model.Over.mul, deg, hom]
  rw [← sub_eq_zero]
  generalize e : limMap L (f · b) * L.limit.act a b s - _ = Z
  refine Mx.rk_eq_zero.1 ((le_of_forall_pos_le_add fun ε p => ?_).antisymm (Mx.rk_nonneg _))
  obtain ⟨δ, z, h⟩ := exists_onto L big thick a p
  obtain ⟨τ, β, x, y, unit, k⟩ := exists_fraction big m z
  have w := (NearSection₂.of_mem big x).mem big (big.smul z).convex
  replace h := (h δ ⟨z, le_rfl⟩).2 _ w (by simp [isUnit_iff_rank.1 unit, z.le])
  rw [← sub_lower_self a] at x w
  rw [← sub_lower] at y
  have := Summit.Model.rk_frobenius Z (L.limit.act a a 1) (L.limit.act (lower a δ) a (Y.seq τ))
  have one : Z * L.limit.act a a 1 = Z := by
    rw [← e, Matrix.sub_mul, Matrix.mul_assoc, L.limit.mul_one m, Matrix.mul_assoc, ← limMap_id, ← limMap_comp]; simp only [Category.id_comp]
  have zero : Z * L.limit.act (lower a δ) a (Y.seq τ) = 0 := by
    rw [← e, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, comm x, ← Matrix.mul_assoc (L.limit.act (t a) (t b) s), L.limit.mul w m,
      L.limit.mul ((deg _ a).symm ▸ w) ((deg a b).symm ▸ m), k, comm y, sub_self]
  rw [one, zero, L.limit.one_mul w, rk_act_one, Mx.rk_zero] at this
  linarith

namespace Twist
variable (T : Twist Y)

theorem exists_values : ∃ μ : Y.flat.C →+* Y.flat.C, (∀ c, ‖μ c‖ = ‖c‖) ∧ ∀ c, μ (ev (move T.J c)) = ev c := by
  let e := T.J.trans TestsBoundedBy.even
  let J : Site ↪ Site := ⟨Function.extend e TestsBoundedBy.even TestsBoundedBy.odd, e.injective.extend_of_disjoint TestsBoundedBy.even.injective TestsBoundedBy.odd.injective disjoint_halves⟩
  exact ⟨moveHom J, Toeplitz.norm_move J, fun c => show move J (move _ (move T.J c)) = move _ c by
    rw [move_trans, move_trans]; congr 1; ext s; exact e.injective.extend_apply ..⟩

@[irreducible] def values : Y.flat.C →+* Y.flat.C := T.exists_values.choose

theorem values_spec : (∀ c, ‖T.values c‖ = ‖c‖) ∧ ∀ c, T.values (ev (move T.J c)) = ev c := by rw [values]; exact T.exists_values.choose_spec

theorem rk_values (A : Matrix α β Y.flat.C) : Mx.rk (A.map T.values) = Mx.rk A := Mx.rk_map T.values_spec.1 A

theorem norm_ring (s) : ‖T.ring s‖ = ‖T.base.fn s‖ := by
  obtain ⟨s, rfl⟩ := (UltraPower.mk_surjective late).comp_left s
  have := tendsto_mk₂ fun q => T.ψ (s q.1 q.2)
  simp only [T.rank, mk₂_apply, ← ultraMap_mk T.ψ T.rank] at this
  exact tendsto_nhds_unique this (tendsto_mk₂ fun q => s q.1 q.2)

def matrices : Matrices T.base.all T.base.C L.n where
  act a b s := (L.limit.act a b (T.ring s)).map T.values
  add m k := by rw [map_add, L.limit.add (T.ring_mem m) (T.ring_mem k), Matrix.map_add _ (map_add _)]
  mul m k := by rw [map_mul, ← L.limit.mul (T.ring_mem m) (T.ring_mem k), Matrix.map_mul]

theorem matrices_act (a b s) : (T.matrices L).act a b s = (L.limit.act a b (T.ring s)).map T.values := rfl

abbrev mod : T.base.Mod H := (T.matrices L).module

theorem reach_mod {s} (m : s ∈ T.base.all.sec ↑(b - a)) : reach (T.mod L) a b s = Mx.rk (L.limit.act a b (T.ring s)) := by
  rw [(T.matrices L).of_module.reach m, matrices_act, rk_values]

theorem dim_mod (a) : dim (T.mod L) a = dim M a := by rw [← Summit.Model.reach_one, T.reach_mod L (T.base.all.one_mem_sub a), map_one, rk_act_one]

theorem isOver (h : Summit.Model.Over.IsOver M a) : Summit.Model.Over.IsOver (T.mod L) a := by
  refine ⟨L.n a, Submodule.subtype _, ((T.matrices L).of_module.shows a).ker, fun c v => ((T.matrices L).of_module.comm (const_mem_sub c a) v).symm.trans ?_⟩
  have : (T.matrices L).act a a (T.base.const c) = ev (UltraPower.mk late c) • (T.matrices L).act a a 1 := by
    rw [matrices_act, matrices_act, ring_const, L.act_const fun _ => h, map_one]
    exact Matrix.ext fun _ _ => (map_mul T.values ..).trans (congrArg (· * _) (T.values_spec.2 _))
  rw [this, smul_mulVec, ((T.matrices L).of_module.shows a).fix]

include big thick in
theorem areThick : AreUniformlyThick tripleUltrafilter.toFilter fun _ => T.mod L := fun a ε p => (exists_onto L big thick a (div_pos p three_pos)).imp fun δ ⟨z, h⟩ =>
  ⟨z, .of_forall fun _ θ k s m l => by
    have fin a : elen ((T.mod L).obj a) ≠ ∞ := Rk_ne_top Module.Finite.fg_top _
    rw [loss_eq (fin _) (fin _), dim_mod, dim_mod, T.reach_mod L (sub_lower_self a θ ▸ m)]
    linarith [(h θ k).1, (h θ k).2 _ (T.ring_mem m) (by rwa [norm_ring])]⟩

include big in
theorem kernels {v r} (h : Summit.Model.Over.IsOver M a) (p : 0 < δ) (c : IsConvex v.1) (k : Kernels M a (v + δ • (convex P).polar H) r) : Kernels (T.mod L) a v r :=
  fun s m u => by
    rw [← add_sub_cancel_left a v] at m c k
    rw [T.reach_mod L m, dim_mod, ← rk_act_one L, ← L.dim_mod]
    exact L.le_rank big (fun _ => h) p c (.of_forall fun _ => k) (T.ring_mem m) (u.map _)

variable (θ : wideUnits Y)

theorem unit_mem (a : Deg H) : θ.1.1 ∈ Y.wide.sec ↑(a - a) := by rw [sub_self]; exact θ.2.1

theorem mat_toHom {A : Matrix (Fin (L.n b)) (Fin (L.n a)) Y.flat.C} (l : L.limit.act b b 1 * A = A) (r : A * L.limit.act a a 1 = A) :
    (T.matrices L).of_module.mat ((T.matrices L).toHom (a := a) (b := b) (A.map T.values)) = A.map T.values := by
  rw [Matrices.mat_toHom, matrices_act, matrices_act, map_one, ← Matrix.map_mul, ← Matrix.map_mul, l, r]

def lim (u : I → (M.obj a ⟶ M.obj b)) : (T.mod L).obj a ⟶ (T.mod L).obj b :=
  (T.matrices L).toHom ((L.limit.act b b θ.1.1 * limMap L u * L.limit.act a a θ⁻¹.1.1).map T.values)

theorem mat_lim (u : I → (M.obj a ⟶ M.obj b)) :
    (T.matrices L).of_module.mat (T.lim L θ u) = (L.limit.act b b θ.1.1 * limMap L u * L.limit.act a a θ⁻¹.1.1).map T.values :=
  T.mat_toHom L (by simp only [← Matrix.mul_assoc, L.limit.one_mul (unit_mem θ b)]) (by rw [Matrix.mul_assoc, L.limit.mul_one (unit_mem θ⁻¹ a)])

include big in
theorem seq_mem {s : I → Y.Ring} (c : IsConvex D) (m : ∀ q, s q ∈ Y.all.sec D) (l : D ≤ D') : Y.seq s ∈ Y.wide.sec D' := wideSec_mono l ((NearSection₂.of_mem big m).mem big c)

include big in
theorem mat_lim_mul {s : I → Y.Ring} (c : IsConvex D) (m : ∀ q, s q ∈ Y.all.sec D) (l : D ≤ (b - a).1) :
    (T.matrices L).of_module.mat (T.lim L θ fun q => mul M a b (s q)) = (L.limit.act a b (θ.1.1 * Y.seq s * θ⁻¹.1.1)).map T.values := by
  have k := seq_mem big c m l
  rw [mat_lim, limMap_mul L fun q => Y.sec_le l (m q), L.limit.mul k (unit_mem θ b), L.limit.mul (unit_mem θ⁻¹ a) (Y.wide.mul_mem_sub k (unit_mem θ b))]

theorem fixed_mem (Y : X.Over) (φ) : fixed Y ((X.chart n₀).x φ) ∈ Y.all.sec (X.val n₀ · φ) :=
  mem_of_chart (Q := fun G => G φ) (by fun_prop) ((Y.variety n₀).unit_mem fun _ => le_rfl)

include big thick in
theorem lim_hom {t : Deg H → Deg H} (deg : ∀ a b, t b - t a = b - a) (f : I → ∀ a, M.obj a ⟶ M.obj (t a))
    (hom : ∀ q a b x, M.act a b x ≫ f q b = f q a ≫ M.act (t a) (t b) x) (a b x) (m : x ∈ T.base.all.deg H (b - a)) :
    (T.mod L).act a b x ≫ T.lim L θ (f · b) = T.lim L θ (f · a) ≫ (T.mod L).act (t a) (t b) x := (T.matrices L).hom_ext <| by
  have e a : (T.matrices L).of_module.mat (T.lim L θ (f · a)) = (limMap L (f · a)).map T.values := by
    rw [mat_lim, ← limMap_hom L big thick deg f hom (unit_mem θ a), Matrix.mul_assoc, L.limit.mul (unit_mem θ⁻¹ a) (unit_mem θ a),
      show θ.1.1 * θ⁻¹.1.1 = 1 from θ.1.mul_inv, ← limMap_id, ← limMap_comp]
    simp only [Category.id_comp]
  obtain ⟨s, k, rfl⟩ := exists_of m
  rw [Matrices.IsMatrixModel.mat_comp, Matrices.IsMatrixModel.mat_comp, e, e, Matrices.IsMatrixModel.mat_act _ k, ← deg a b, Matrices.IsMatrixModel.mat_act _ ((deg a b).symm ▸ k), matrices_act, matrices_act,
    ← Matrix.map_mul, ← Matrix.map_mul, limMap_hom L big thick deg f hom (T.ring_mem k)]

def ultra (fix : ∀ φ, T.ψ (T.change.hom ((X.chart n₀).x φ)) = Y.flat.change.hom ((X.chart n₀).x φ)) : Ultra n₀ tripleUltrafilter M (T.mod L) where
  lim a b := .mk' (T.lim L θ) fun u v => (T.matrices L).hom_ext <| by
    rw [Matrices.IsMatrixModel.mat_add, mat_lim, mat_lim, mat_lim, ← Matrix.map_add _ (map_add _), ← Matrix.add_mul, ← Matrix.mul_add]
    rw [show limMap L (u + v) = limMap L u + limMap L v from (congrArg limitMatrix (funext fun q => (L.of q).mat_add ..)).trans (Summit.Model.limitMatrix_add ..)]
  comp {a b c} u v := (T.matrices L).hom_ext <| by
    simp only [AddMonoidHom.mk'_apply, Matrices.IsMatrixModel.mat_comp, mat_lim, ← Matrix.map_mul, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ (L.limit.act b b _) (L.limit.act b b _), L.limit.mul (unit_mem θ b) (unit_mem θ⁻¹ b), show θ⁻¹.1.1 * θ.1.1 = 1 from θ.1.inv_mul, ← limMap_id]
    rw [Matrix.mul_assoc _ (limMap L v), ← limMap_comp, Matrix.mul_assoc _ (limMap L _) (limMap L u), ← limMap_comp]; simp only [Category.id_comp]
  rank {_ _ _ _ a b} u := by
    have e : Mx.rk (glue fun j i => L.limit.act (b j) (b j) θ.1.1 * limMap L (u · j i) * L.limit.act (a i) (a i) θ⁻¹.1.1) = Mx.rk (glue fun j i => limMap L (u · j i)) := by
      refine (Matrices.rk_glue_le ..).antisymm (.trans (le_of_eq ?_) (Matrices.rk_glue_le (fun j => L.limit.act (b j) (b j) θ⁻¹.1.1) _ fun i => L.limit.act (a i) (a i) θ.1.1))
      simp only [← Matrix.mul_assoc, L.limit.mul (unit_mem θ _) (unit_mem θ⁻¹ _)]
      simp only [Matrix.mul_assoc, L.limit.mul (unit_mem θ _) (unit_mem θ⁻¹ _), show θ⁻¹.1.1 * θ.1.1 = 1 from θ.1.inv_mul, ← limMap_id, ← limMap_comp, Category.id_comp,
        Category.comp_id]
    rw [(T.matrices L).of_module.mapRank_eq, funext fun q => (L.of q).mapRank_eq (u q)]
    simp only [AddMonoidHom.mk'_apply, mat_lim]
    rw [← T.rk_values] at e
    exact (Summit.Model.tendsto_limitMatrix _).mono_right (congrArg 𝓝 e).ge
  scalar {a b φ} l := (T.matrices L).hom_ext <| by
    have e : T.ring (fixed T.base ((X.chart n₀).x φ)) = Y.seq fun _ => fixed Y ((X.chart n₀).x φ) := T.ring_eq fun _ _ => fix φ
    rw [AddMonoidHom.mk'_apply, T.mat_lim_mul L big θ (Divisors.unit_mem (X.unit n₀ φ)) (fun _ => fixed_mem Y φ) l,
      Matrices.IsMatrixModel.mat_act _ (T.base.sec_le l (fixed_mem _ φ)), matrices_act, e,
      Subring.mem_center_iff.1 (seq_central (b := fun _ => fixed Y ((X.chart n₀).x φ)) fun _ => Subring.mem_center_iff.2 fun s => funext fun n => ((Y.variety n₀).commute_unit φ (s n)).symm) θ.1.1]
    exact congrArg (fun s => (L.limit.act a b s).map T.values) (θ.1.mul_inv_cancel_right _)
  hom f := ⟨GrMod.homMk _ (T.lim_hom L big thick θ (t := id) (fun _ _ => rfl) (f · |>.app) (f · |>.comm)), fun _ => rfl⟩
  twist {t} f := ⟨GrMod.homMk _ (T.lim_hom L big thick θ (t := (· + t)) (fun _ _ => add_sub_add_right_eq_sub ..) (f · |>.app) (f · |>.comm)), fun _ => rfl⟩

theorem spans {fix S} {B : I → Set Y.Ring} (c : IsConvex D) (sub : S ⊆ (T.base.all.sec D : Set T.base.Ring)) (mem : ∀ q, B q ⊆ Y.all.sec D)
    (h : ∀ {γ : Type} [Fintype γ] {s : γ → T.base.Ring}, (∀ k, s k ∈ S) →
    ∃ τ : wideUnits Y, ∀ k, ∃ t : I → Y.Ring, (∀ q, t q ∈ combs (B q)) ∧ τ.1.1 * T.ring (s k) * θ.1.1 = Y.seq t) : (T.ultra (n₀ := n₀) L big thick θ fix).Spans D S B := by
  refine ⟨mem, fun m => ?_⟩
  obtain ⟨τ, h⟩ := h m
  choose t n e using h
  refine ⟨fun q k => t k q, fun q k => n k q, fun a b l => ?_⟩
  let f (θ : wideUnits Y) := (T.matrices L).toHom (a := b) (b := b) ((L.limit.act b b θ.1.1).map T.values)
  have mat θ : (T.matrices L).of_module.mat (f θ) = _ := T.mat_toHom L (L.limit.one_mul (unit_mem θ b)) (L.limit.mul_one (unit_mem θ b))
  have inv θ : f θ ≫ f θ⁻¹ = 𝟙 _ := (T.matrices L).hom_ext <| by
    have := (T.matrices L).of_module.mat_act (T.base.all.one_mem_sub b)
    rw [sub_self, of_one, GrMod.act_one] at this
    rw [this, Matrices.IsMatrixModel.mat_comp, mat, mat, ← Matrix.map_mul, L.limit.mul (unit_mem θ b) (unit_mem θ⁻¹ b), show θ⁻¹.1.1 * θ.1.1 = 1 from θ.1.inv_mul, matrices_act, map_one]
  refine ⟨⟨f (θ * τ), f (θ * τ)⁻¹, inv _, by simpa only [inv_inv] using inv (θ * τ)⁻¹⟩, fun k => (T.matrices L).hom_ext ?_⟩
  have m := T.base.sec_le l (sub (m k))
  refine .trans ?_ (T.mat_lim_mul L big θ c (fun q => combs_le (mem q) (n k q)) l).symm
  rw [Matrices.IsMatrixModel.mat_comp, mat, Matrices.IsMatrixModel.mat_act _ m, matrices_act, ← Matrix.map_mul, L.limit.mul (T.ring_mem m) (unit_mem _ b), ← e]
  simp [mul_assoc]

end Twist
end FormsAsCovers.Summit.Transport
