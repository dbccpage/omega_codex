import Gln.GaussianModel.Foundations.Laurent.RichFields.ExchangeableElements
import Gln.GaussianModel.Foundations.Laurent.Limits.UltrapowerDescent
import Gln.GaussianModel.Foundations.Laurent.Limits.UltrapowerScalars
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Ultrapower

noncomputable section
namespace GaussianFoundations.Laurent
open Lin.Sub Function Filter Topology Set
open Galois (SubField SitedFieldEmbedding)
open Inertia (Rich IsScalars)

section
open Polynomial
variable {F F' ι : Type} [OpField F] [OpField F'] {φ : F →ₒ F'}

theorem scalar_integral (h : φ.IsGalois) : φ.scalar.IsIntegral := fun s => by
  obtain ⟨Δ, _, _, _, _, ρ, o⟩ := h
  obtain ⟨S, m⟩ : ∃ S : Finset (Scalar F'), ∀ r, r ∈ S ↔ ∃ d, (ρ d).scalar s = r := by
    refine (IsLocallyConstant.range_finite ((IsLocallyConstant.iff_eventually_eq _).2 fun d => ?_)).exists_finset
    refine (Metric.tendsto_nhds.1 ((ρ.continuous (algebraMap _ _ s)).tendsto d) 1 one_pos).mono fun e l => by_contra fun n => l.ne ?_
    simpa [dist_eq_norm] using rank_scalar (sub_ne_zero.2 n)
  have mul d e r : (ρ d).scalar ((ρ e).scalar r) = (ρ (d * e)).scalar r := Subtype.ext (ρ.mul_apply ..).symm
  have e d : (∏ r ∈ S, (X - C r)).map (ρ d).scalar = ∏ r ∈ S, (X - C r) := by
    rw [Polynomial.map_prod]
    refine Finset.prod_nbij (ρ d).scalar (by simp [m, mul]) (ρ d).scalar.injective.injOn (fun r k => ?_) (by simp)
    obtain ⟨e, rfl⟩ := (m r).1 k
    exact ⟨_, (m _).2 ⟨d⁻¹ * e, rfl⟩, by simp [mul]⟩
  obtain ⟨P, e, -, u⟩ := lifts_and_natDegree_eq_and_monic (f := φ.scalar) ((lifts_iff_coeff_lifts (∏ r ∈ S, (X - C r))).2 fun n => by
    obtain ⟨x, k⟩ := (o.mem_range (x := algebraMap _ _ ((∏ r ∈ S, (X - C r)).coeff n))).2 fun d => by rw [← OpHom.algebraMap_scalar, ← coeff_map (ρ d).scalar, e]
    obtain ⟨c, rfl⟩ := exists_scalar (x := x) fun g => φ.smul_eq_iff.1 (by simp [k])
    exact ⟨c, Subtype.ext k⟩) (monic_prod_X_sub_C ..)
  exact ⟨P, u, by rw [← eval_map, e, eval_prod]; exact Finset.prod_eq_zero ((m s).2 ⟨1, Subtype.ext (ρ.one_apply _)⟩) (by simp)⟩

theorem perfect_of_sequences {K L : Type} [Field K] [Field L] [PerfectField K] {f : (ι → K) →+* L} (s : Surjective f) : PerfectField L := by
  obtain ⟨p, _⟩ := ExpChar.exists K
  have := expChar_of_injective_ringHom (f.comp (Pi.constRingHom ι K)).injective p
  have := PerfectRing.ofSurjective L p <| s.forall.2 fun x =>
    ⟨f ((frobeniusEquiv K p).symm ∘ x), (map_pow f ..).symm.trans (congrArg f (by ext; simp))⟩
  exact PerfectRing.toPerfectField L p

end

variable {F L L' : Lin} [Tensor F] [Tensor L] [Tensor L'] {ι E R Ω : Type} [Finite ι] [OpField E] [OpField R] [Field Ω] {X : L.Sub ι} {φ : SitedFieldEmbedding F L}

abbrev twoIndices : Filter (ℕ × ℕ) := (hyperfilter ℕ).1 ×ˢ (hyperfilter ℕ).1

def steady (σ : ℕ → SitedFieldEmbedding L L') : SubField L :=
  ⟨asymptotic twoIndices (fun p => (σ p.1).toEmb) fun p => (σ p.2).toEmb, closed_asymptotic _ _ _, by simp [asymptotic]⟩

theorem steady_apply {σ : ℕ → SitedFieldEmbedding L L'} : steady σ X ↔ Tendsto (fun p => dist (σ p.1 X) (σ p.2 X)) twoIndices (𝓝 0) := .rfl

theorem mem_steady_ops {σ : ℕ → E →ₒ R} {x : E} : x ∈ (steady fun n => (σ n).toLin).ops ↔ Tendsto (fun p => ‖σ p.1 x - σ p.2 x‖) twoIndices (𝓝 0) := by
  simp only [mem_ops, steady_apply, OpHom.toLin_graph, Op.dist_graph, ← map_sub (toOp R), OpHom.rank_map]
  exact ⟨fun h => by simpa using h.const_mul 2⁻¹, fun h => by simpa using h.const_mul 2⟩

def Bounded (φ : SitedFieldEmbedding F L) (X : L.Sub ι) : Prop :=
  ∀ ⦃R : Type⦄ [OpField R] (σ : ℕ → SitedFieldEmbedding L (lin R)), (∀ n, (σ n).comp φ = (σ 0).comp φ) → steady σ X

theorem Bounded.image (h : Bounded φ X) (ψ : SitedFieldEmbedding L L') {φ'} (e : ψ.comp φ = φ') : Bounded φ' (ψ X) := e ▸ fun _ _ σ => h fun n => (σ n).comp ψ

variable [Complete F]

variable (F E) in
structure Envelope where
  emb : SitedFieldEmbedding F (lin E)
  mem {ι : Type} [Finite ι] {X : (lin E).Sub ι} : Bounded emb X → emb.range X

namespace Envelope
variable (V : Envelope F E) {x : E} {ω : Ω →+* Op F}

def Agree (σ : ℕ → E →ₒ R) : Prop := ∀ m n x, σ m (V.emb.ops x) = σ n (V.emb.ops x)

theorem mem_of_steady {X : (lin E).Sub ι} (h : ∀ ⦃R : Type⦄ [OpField R] ⦃σ : ℕ → E →ₒ R⦄, V.Agree σ → steady (fun n => (σ n).toLin) X) : V.emb.range X :=
  V.mem fun R _ σ a => by
    choose s e using fun n => OpHom.exists_toLin (σ n)
    obtain rfl := funext e
    exact h fun m n x => by simpa using congr($((a m).trans (a n).symm).ops x)

theorem exists_op (h : ∀ ⦃R : Type⦄ [OpField R] ⦃σ : ℕ → E →ₒ R⦄, V.Agree σ → Tendsto (fun p => ‖σ p.1 x - σ p.2 x‖) twoIndices (𝓝 0)) :
    ∃ y, V.emb.ops y = x := mem_range_ops.1 (V.mem_of_steady fun _ _ _ a => mem_steady_ops.2 (h a))

variable (s : IsScalars ω)

def scalar : Ω →+* Scalar E := (V.emb.ops.comp ω).codRestrict (lying _ ∅) fun x => Lies.of_fixed fun g =>
  (ops_smul g).symm.trans (congrArg V.emb.ops ((s _).1 ⟨x, rfl⟩ g))

@[simp] theorem algebraMap_scalar (c) : algebraMap _ E (V.scalar s c) = V.emb.ops (ω c) := rfl

theorem exists_scalar {c : Scalar E}
    (h : ∀ ⦃R : Type⦄ [OpField R] ⦃σ : ℕ → E →ₒ R⦄, V.Agree σ → ∀ᶠ p in twoIndices, (σ p.1).scalar c = (σ p.2).scalar c) : ∃ a, V.scalar s a = c := by
  obtain ⟨y, e⟩ := V.exists_op (x := algebraMap _ _ c) fun _ _ _ a => tendsto_const_nhds.congr' ((h a).mono fun _ e => by simp [← OpHom.algebraMap_scalar, e])
  obtain ⟨a, rfl⟩ := (s y).2 fun g => ops_injective (φ := V.emb) (by simp [e])
  exact ⟨a, Subtype.ext e⟩

theorem exists_scalar_of_near {c : Scalar E} {y} (h : dist (algebraMap _ E c) (V.emb.ops y) < 1 / 2) : ∃ a, V.scalar s a = c :=
  V.exists_scalar s fun R _ σ a => .of_forall fun p => by_contra fun n => by
    have r := rank_scalar (sub_ne_zero.2 n)
    have d := dist_triangle_right (σ p.1 (algebraMap _ E c)) (σ p.2 (algebraMap _ E c)) (σ p.1 (V.emb.ops y))
    rw [(σ _).isometry.dist_eq, a _ p.2, (σ _).isometry.dist_eq, dist_eq_norm] at d
    simp only [map_sub, OpHom.algebraMap_scalar] at r; linarith

variable [Rich F]

open AlgClosure in
def closure (a : Galois.IsClosure (⊤ : SubField F) ⊤) : Envelope F (AlgClosure E) := ⟨(AlgClosure.emb E).toLin.comp V.emb, by
  set φ := (AlgClosure.emb E).toLin.comp V.emb
  let ρ := (action E).toAction
  have fix : ρ.fixed = _ := OpAction.over_iff.1 (galois E)
  have old d : (ρ d).comp φ = φ := SitedFieldEmbedding.ext fun _ _ _ => ρ.fixed_apply.1 (fix ▸ SitedFieldEmbedding.range_self ..) d
  obtain ⟨N, m⟩ : ∃ N : SubField _, ∀ {ι} [Finite ι] {X : Lin.Sub _ ι}, N X ↔ Bounded φ X :=
    ⟨⨅ (R : Type) (_ : OpField R) (σ : ℕ → SitedFieldEmbedding _ (lin R)) (_ : ∀ n, (σ n).comp φ = (σ 0).comp φ), steady σ, by simp [Bounded]⟩
  obtain ⟨ρ', e⟩ := ρ.exists_induced N.incl fun d _ _ X => N.range_incl.symm ▸ m.2 ((m.1 (N.incl_mem X)).image _ (old d))
  have : ρ'.fixed = φ.range.preimage N.incl := SubField.ext fun ι _ X => by
    simp only [ρ'.fixed_apply, ← N.incl.eq_iff, e, SubField.preimage_apply]
    refine ⟨fun h => ?_, fun ⟨Y, _, e⟩ d => e ▸ congr($(old d) Y)⟩
    obtain ⟨Y, -, e⟩ := fix ▸ ρ.fixed_apply.2 h
    obtain ⟨Z, -, rfl⟩ := V.mem_of_steady (X := Y) fun R _ σ a => by
      have k n : (σ n).toClosure.toLin (N.incl X) = (AlgClosure.emb R).toLin ((σ n).toLin Y) :=
        e ▸ (by simpa only [OpHom.toLin_comp_eq] using! congr($((σ n).toClosure_comp).toLin Y))
      simpa [steady_apply, k] using m.1 (N.incl_mem X) (fun n => (σ n).toClosure.toLin) fun n => Rich.fEmb_ext fun x => by
        rw [← graph_ops, ← graph_ops]; simp [φ, a n 0]
    exact ⟨Z, trivial, e⟩
  exact @fun _ _ _ h => a.2 _ φ N (Galois.isGaloisExt_iff.2 ⟨φ.range_le.2 fun _ _ X => m.2 fun _ _ σ a => tendsto_const_nhds.congr fun p =>
    zero_eq_dist.2 congr($((a p.1).trans (a p.2).symm) X), this ▸ ρ'.isGalois⟩) (m.2 h)⟩

variable (Λ : Ultra (hyperfilter ℕ) (fun _ => F) L) [Λ.Termwise]

theorem exists_reindex {I : Type} {U : Ultrafilter I} (Γ : Ultra U (fun _ => F) L') [Γ.Termwise] {f : I → ℕ} (u : Tendsto f U (hyperfilter ℕ)) :
    ∃ σ : SitedFieldEmbedding L L', ∀ {ι} [Finite ι] (A : ℕ → F.Sub ι), σ (Λ.lim A) = Γ.lim fun i => A (f i) := by
  choose r e using fun ι (_ : Finite ι) (Y : L.Sub ι) => Ultra.surjective Λ Y
  obtain ⟨σ, s⟩ : ∃ σ : ∀ {ι} [Finite ι], L.Sub ι → L'.Sub ι, ∀ {ι} [Finite ι] (A : ℕ → F.Sub ι), σ (Λ.lim A) = Γ.lim fun i => A (f i) :=
    ⟨fun Y => Γ.lim fun i => r _ ‹_› Y (f i), fun A => (Ultra.lim_eq_iff Γ).2 (((Ultra.lim_eq_iff Λ).1 (e _ _ (Λ.lim A))).comp u :)⟩
  refine ⟨⟨⟨.mk' σ (fun X Y => ?_) (fun g X => ?_) fun g X => ?_, fun X => (?_ : rk (σ X) = _)⟩, fun g X => (?_ : σ _ = perm g (σ X))⟩, s⟩ <;>
    obtain ⟨A, rfl⟩ := Ultra.surjective Λ X
  · obtain ⟨B, rfl⟩ := Ultra.surjective Λ Y
    rw [← Λ.lim_inf trivial trivial, s, s, s]; simp
  · rw [← Λ.lim_map g trivial, s, s]; simp
  · rw [← Λ.lim_comap g trivial, s, s]; simp
  · rw [s]; exact tendsto_nhds_unique (Ultra.tendsto_rk Γ _) ((Ultra.tendsto_rk Λ A).comp u)
  · rw [← Λ.lim_perm g trivial, s, s]; simp

open UltraPower in
theorem mem_ultra (d : ∀ {ι} [Finite ι] (X : F.Sub ι), φ X = Λ.lim fun _ => X) (h : Bounded φ X) : φ.range X := by
  obtain ⟨U, f, t⟩ := exists_indices (hyperfilter ℕ)
  have u k : Tendsto (f k) U (hyperfilter ℕ) := (UltraPower.tendsto_fst _).comp (t k _ k.lt_succ_self)
  have : Unbounded U.1 := ⟨_, (u 0).mono_right Nat.hyperfilter_le_atTop⟩
  obtain ⟨K, _, Γ, _⟩ := Ultra.exists_tensor U fun _ => F
  have := Ultra.complete Γ; have := products_ultra Γ fun _ => Inertia.Rich.out
  choose σ e using fun k => exists_reindex Λ Γ (u k)
  obtain ⟨A, rfl⟩ := Ultra.surjective Λ X
  replace h := h (fun k => (toOp (Op K)).toSitedFieldEmbedding.comp (σ k)) fun k => SitedFieldEmbedding.ext fun _ _ X => by simp [d, e]
  simp only [steady_apply, SitedFieldEmbedding.comp_apply, Emb.dist_eq, e] at h
  refine (φ.range.closed ι).closure_subset (Metric.mem_closure_iff.2 fun ε p => ?_)
  obtain ⟨k, h⟩ := (h.eventually_lt_const (half_pos p)).curry.exists
  obtain ⟨l, h, kl⟩ := (h.and (Nat.hyperfilter_le_atTop (eventually_gt_atTop k))).exists
  replace h := ((Ultra.tendsto_dist Γ (fun i => A (f k i)) fun i => A (f l i)).eventually_le_const h).frequently
  replace h : ∃ᶠ p in pairs (hyperfilter ℕ), dist (A (Prod.fst p)) (A p.2) ≤ ε / 2 := (t k l kl).frequently h
  obtain ⟨i, h⟩ := ((eventually_pairs _).1 h.eventually).exists
  dsimp only at h
  refine ⟨_, φ.range_self (A i), ?_⟩
  rw [d, dist_comm]; exact (le_of_tendsto (Ultra.tendsto_dist Λ (fun _ => A i) A) h).trans_lt (half_lt_self p)

theorem exists_lim : ∃ f : (ℕ → Op F) →+* Op L, Surjective f ∧ ∀ x, (f x).graph = Λ.lim fun i => (x i).graph := by
  choose f e using fun x : ℕ → Op F => (Op.exists_graph (Γ := Λ.lim fun i => (x i).graph)).2
    ⟨(Λ.lim_map _ trivial).symm.trans (by simp), (Λ.lim_comap _ trivial).symm.trans (by simp)⟩
  refine ⟨.mk' ⟨⟨f, Op.graph_inj.1 ?_⟩, fun _ _ => Op.graph_inj.1 ?_⟩ fun _ _ => Op.graph_inj.1 ?_, fun y => ?_, e⟩
  iterate 3 simp [e, Op.graph_one, Op.graph_mul, Op.graph_add, relOfMat, relComp, relProd, relSymm]
  obtain ⟨X, h⟩ := Ultra.surjective Λ y.graph
  choose c d s using fun i => IsModularLattice.exists_disjoint_and_sup_eq (inf_le_left : X i ⊓ .ker .fst ≤ _)
  choose x l using fun i => Rich.exists_extension (c := c i) (by rw [disjoint_iff, ← (d i).eq_bot, inf_right_comm, inf_eq_right.2 (le_sup_right.trans (s i).le)])
  have := Ultra.lim_mono Λ (.of_forall fun i => (s i).ge.trans (sup_le_sup_left (l i) _))
  have z : y.graph ⊓ .ker .fst = ⊥ := rk_eq_zero.1 (by simpa using rk_exact .fst y.graph)
  exact ⟨x, (Op.eq_of_graph_le (y := f x) (by simpa [h, z, e] using this)).symm⟩

variable (F)

theorem _root_.GaussianFoundations.Laurent.exists_envelope : ∃ (E : Type) (_ : OpField E) (_ : Envelope F E),
    ∀ {Ω : Type} [Field Ω] {ω : Ω →+* Op F}, IsScalars ω → PerfectField Ω → PerfectField (Scalar E) := by
  obtain ⟨L, _, Λ, _⟩ := Ultra.exists_tensor (hyperfilter ℕ) fun _ => F
  have := Ultra.complete Λ; have := products_ultra Λ fun _ => Inertia.Rich.out
  let j := (toOp (Op L)).toSitedFieldEmbedding
  have a {ι} [Finite ι] (X : Lin.Sub _ ι) : j ((ofOp _).toSitedFieldEmbedding X) = X := by rw [← SitedFieldEmbedding.comp_apply, ← OpHom.toFEmb_comp]; simp
  let V : Envelope F (Op L) := ⟨j.comp ⟨Λ.diag, Λ.diag_perm⟩, fun h =>
    (mem_ultra (φ := ⟨Λ.diag, Λ.diag_perm⟩) Λ (fun _ => rfl) (h.image (ofOp _).toSitedFieldEmbedding (SitedFieldEmbedding.ext fun _ _ _ => j.eq_iff.1 (a _)))).imp fun _ e => ⟨e.1, (congrArg (j ·) e.2).trans (a _)⟩⟩
  refine ⟨_, _, V, fun {Ω} _ {ω} s _ => ?_⟩
  obtain ⟨f, o, e⟩ := exists_lim Λ
  have copy (g : Sym) x : g • f x = f (g • x) := Op.graph_inj.1 (by simp [e])
  have eq x y : f x = f y ↔ Tendsto (fun i => ‖V.emb.ops (x i) - V.emb.ops (y i)‖) (hyperfilter ℕ) (𝓝 0) := by
    simp only [← Op.graph_inj, e, Ultra.lim_eq_iff, Op.dist_graph, ← map_sub, rank_ops]
    exact ⟨fun h => by simpa using h.const_mul 2⁻¹, fun h => by simpa using h.const_mul 2⟩
  refine perfect_of_sequences (L := Scalar (Op L)) (f := (f.comp (ω.compLeft ℕ)).codRestrict (lying _ ∅) fun c => Lies.of_fixed fun g =>
    (copy ..).trans (congrArg f (funext fun _ => (s _).1 ⟨_, rfl⟩ g))) fun c => ?_
  obtain ⟨x, h⟩ := o (algebraMap _ _ c)
  obtain ⟨d, k⟩ := Laurent.exists_scalar (x := UltraPower.mk (hyperfilter ℕ) fun i => V.emb.ops (x i)) fun g => by
    rw [UltraPower.smul_mk, UltraPower.mk_eq_mk]; simpa using (eq (g • x) x).1 (by simp [← copy, h])
  obtain ⟨d, rfl⟩ := UltraPower.mkScalar_surjective _ d
  rw [UltraPower.algebraMap_mkScalar, UltraPower.mk_eq_mk] at k
  obtain ⟨b, l⟩ := ((k.eventually_lt_const one_half_pos).mono fun i l => V.exists_scalar_of_near s ((dist_eq_norm ..).trans_lt l)).choice
  exact ⟨b, Subtype.ext (((eq (ω ∘ b) x).2 (k.congr' (l.mono fun i e => by simp [← e]))).trans h)⟩

variable {F}

theorem _root_.GaussianFoundations.Laurent.exists_closed_envelope (a : Galois.IsClosure (⊤ : SubField F) ⊤) :
    ∃ (E : Type) (_ : OpField E) (_ : AlgClosed E) (_ : Envelope F E),
      ∀ {Ω : Type} [Field Ω] {ω : Ω →+* Op F}, IsScalars ω → PerfectField Ω → PerfectField (Scalar E) := by
  obtain ⟨E, _, V, h⟩ := exists_envelope F
  refine ⟨_, _, inferInstance, V.closure a, fun s p => ?_⟩
  have := h s p; have := scalar_integral (AlgClosure.galois E).isGalois
  algebraize [(AlgClosure.emb E).scalar]
  exact Algebra.IsAlgebraic.perfectField (K := Scalar E)

end GaussianFoundations.Laurent.Envelope
