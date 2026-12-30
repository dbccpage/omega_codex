import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GenericFibre.Monomials
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Periods.Main

noncomputable section
namespace FormsAsCovers.Blur.Bridge
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology FormsAsCovers.Blur.True 𝔸
open FormsAsCovers.Powers hiding Link
open GaussianFoundations.Laurent (Op OpHom UltraPower)
open Grand.Variety (late emb ev od tens excess)
open Grand.Volume (vol)
open Grand.Toric (points seg)
open Hodge (bell)
open Periods (exponents include' toFactor Narrow IsTotal degree ζ)
open scoped Pointwise Grand.Volume GaussianFoundations.Laurent

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {V : Submodule ℚ (Test (Fin n) ℝ)} {δ δ' : ℝ} {t : ℚ}

local notation "Ω" => Op (Sht (matrices L) n)

variable (C : Cone (Sht.Ground L n) (Op (Sht (matrices L) n)) V) {N : Set C.G}

structure IsFlow (c : ℚ) (φ : C.G →ₒ C.G) : Prop where
  emb_eq (a : Ω) : φ (emb Ω C.G a) = emb Ω C.G (OpHom.ofFEmb ((Periods.scaling L n).emb c) a)
  x_eq (v : V) : φ (C.x v) = C.x (c • v)

theorem exists_flow [Countable V] {c : ℚ} (p : 0 < c) : ∃ φ, IsFlow C c φ :=
  (C.out.extend (.ofFEmb ((Periods.scaling L n).emb c)) (OpHom.ofFEmb ((Periods.scaling L n).emb (c : ℝ)⁻¹)).toRingHom (DistribSMul.toAddMonoidHom V c)
    (flow_cancel (by positivity) (by simp [p.ne'])) (smul_right_injective V p.ne')).imp fun _ h => ⟨h.1, h.2⟩

theorem exists_acts [Countable V] {𝔾 : Subgroup (GL (Fin n) 𝔸)} (lin : 𝔾 ≤ linearGL n) (det : ∀ g ∈ 𝔾, 𝔸.absDet g = 1) (suits : Suits 𝓖 𝔾)
    (stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V) : ∃ γ : 𝔾 → C.G →ₒ C.G, Periods.Acts 𝓖 C γ := by
  choose γ a b using fun g : 𝔾 => C.out.extend (OpHom.ofFEmb (Sht.act _ g.1)) (OpHom.ofFEmb (Sht.act _ g.1⁻¹)).toRingHom
    (.mk' (fun v => ⟨_, stable g v⟩) fun _ _ => Subtype.ext (smul_add ..)) (fun a => Op.graph_inj.1 (by simp [Sht.act_act _ (inv_mem (lin g.2)) (lin g.2)]))
    fun _ _ e => Subtype.ext (MulAction.injective g.1 (congrArg Subtype.val e))
  exact ⟨γ, lin, det, suits, stable, a, b⟩

variable {C}

theorem narrow_mono : Narrow 𝓖 C δ N → δ ≤ δ' → Narrow 𝓖 C δ' N | ⟨g, t, fin, sub, h⟩, l => ⟨g, t, fin, sub, h.mono fun _ h => h.mono l⟩

theorem narrow_insert (k : Laurent.Sym) : Narrow 𝓖 C δ N → Narrow 𝓖 C δ (insert 1 ((k • ·) '' N)) := by
  rintro ⟨g, t, fin, sub, h⟩
  refine ⟨g * k⁻¹, insert (0, 1) t, fin.insert _, ?_, h.mono fun i ⟨X, A, r, o, s, h⟩ => ⟨X, A, r, o, ?_, h⟩⟩ <;> simp only [Set.image_insert_eq]
  · refine Set.insert_subset (.inl ?_) (.trans (by simpa only [Set.image_image, mul_smul, inv_smul_smul] using sub) (Set.subset_insert ..))
    rw [smul_one, map_one, mul_one]; exact C.x.map_zero_eq_one.symm
  · exact Set.insert_subset (by simpa [Compositum.units] using o) s

theorem eventually_narrow (a : Ω) (p : 0 < δ) : ∀ᶠ k : ℕ in atTop, Narrow 𝓖 C δ {emb Ω C.G (OpHom.ofFEmb ((Periods.scaling L n).emb (k : ℝ)⁻¹) a)} := by
  refine ((tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).eventually (eventually_tinySet_flow (Periods.total 𝓖) () a p)).mono fun k h => ?_
  rw [show (Periods.total 𝓖).op () a = a from Op.graph_inj.1 (by simp [Compositum.op]; rfl), Function.comp_apply] at h
  generalize OpHom.ofFEmb ((Periods.scaling L n).emb (k : ℝ)⁻¹) a = b at h
  obtain ⟨g, e⟩ := QuaternionForms.exists_move_eq TestsBoundedBy.odd b
  exact ⟨1, {(0, b)}, Set.finite_singleton _, by simp [show C.x ⟨(0 : Exponent n).val, V.zero_mem⟩ = 1 from C.x.map_zero_eq_one, -Exponent.val_zero],
    .of_forall fun _ => (h.copy g).subset (by simpa [Compositum.units] using! e)⟩

variable (𝓖 C) in
set_option maxHeartbeats 800000 in
theorem exists_flowing (two : 2 ≤ frank n) : ∃ (Y : Numbers (exponents V) (2 * frank n)) (c : ℝ), 0 < c ∧
    (∀ P, IsPolytope P → vol Y P = c * vol 𝓖.numbers fun G => P (G.comp (exponents V).subtype.toAddMonoidHom)) ∧
    ∃ (J : Type) (U : Ultrafilter J) (B : Bases (Sht.Ground L n) C.G Y U), (∀ ψ, B.x ψ = C.x (include' V ψ)) ∧ (∀ δ > 0, ∀ᶠ j in U, Narrow 𝓖 C δ (B.base j)) ∧
      (∀ c φ, 0 < c → IsFlow C c φ → ∀ δ > 0, ∀ᶠ j in U, Narrow 𝓖 C δ (φ '' B.base j)) ∧ ∀ Q, IsPolytope Q → ∀ ε > 0, ∃ δ > 0, ∀ N, Narrow 𝓖 C δ N → B.Keeps Q ε N := by
  classical
  obtain ⟨R⟩ : Nonempty (Unit → 𝓖.factor.Ruler) := inferInstance
  obtain ⟨𝓢⟩ : Nonempty ((Periods.total 𝓖).smallness.Stable late ((Periods.total 𝓖).ruler R)) := inferInstance
  obtain ⟨e, c, pc, eq⟩ := Periods.exists_numbers 𝓢
  have num (z) : (((Periods.total 𝓖).numbers 𝓢 e).comap (toFactor 𝓖 V)).num z = c * 𝓖.numbers.num (Chow.map (exponents V).subtype.toAddMonoidHom z) := by
    rw [← eq, Numbers.comap_num, toFactor, Chow.map_comp]; rfl
  have inj : Function.Injective (include' V).toAddMonoidHom := fun _ _ h => Subtype.ext (Exponent.ext (congrArg Subtype.val h))
  obtain ⟨𝔏, lim, reads, sizes, small⟩ := exists_covering (Periods.total 𝓖) 𝓢 e (toFactor 𝓖 V) (x := C.x.compAddMonoidHom (include' V).toAddMonoidHom)
    (fun g _ => (C.out.scalar _).2 g) (adjoins_comp C.out.adjoins inj) (by omega)
  have same : sizes.Narrow = Narrow 𝓖 C := by ext δ N; rw [Covering.Sizes.Narrow, small]; rfl
  obtain ⟨J, U, B, ex, base, keeps⟩ := exists_bases sizes
  rw [same] at base keeps
  refine ⟨_, c, pc, fun P p => by rw [Grand.Volume.vol, Grand.Volume.vol, num, map_pow, Chow.map_of _ p.toric, mul_div_assoc], J, U, B, DFunLike.congr_fun ex,
    fun δ z => (base (.id _) ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ => Covering.mono .., fun δ z => ⟨δ, z, by simp⟩⟩ δ z).mono fun j h => Set.image_id (B.base j) ▸ h,
    fun c φ p h => base φ ⟨_, (c • ·), h.1, fun ψ => (h.2 _).trans (congrArg C.x (map_smul (include' V) c ψ).symm), fun ψ => ?_, small ▸ fun δ q =>
      (exists_pos_mul_lt q (max (c : ℝ) 1)).imp fun η h => ⟨h.1, fun _ k => (tinySet_flow _ (Rat.cast_pos.2 p) k).mono h.2.le⟩⟩, keeps⟩
  change ((Periods.total 𝓖).monos 𝓢).Mono (toFactor 𝓖 V (-(c • ψ))) (OpHom.ofFEmb ((Periods.scaling L n).emb c) ∘ (Periods.total 𝓖).units (toFactor 𝓖 V) (-ψ))
  rw [← smul_neg, map_rat_smul (toFactor 𝓖 V)]; generalize -ψ = ψ
  obtain rfl | n := eq_or_ne ψ 0
  · rw [map_zero, smul_zero]; convert ((Periods.total 𝓖).monos 𝓢).one; ext1; simp [Compositum.units]
  rw [show (Periods.total 𝓖).units (toFactor 𝓖 V) ψ = (Periods.total 𝓖).unit (toFactor 𝓖 V ψ) from dite_eq_right n, Compositum.unit, Compositum.flow_word _ (Rat.cast_pos.2 p)]
  exact (Periods.total 𝓖).mono_word 𝓢 fun j => ⟨_, (𝓖.factor.isUnits.agrees_rep (toFactor 𝓖 V ψ j)).flow 𝓖.factor.stable p,
    funext fun n => by simp only [Function.comp, Grand.Volume.ofMap_hom]⟩

variable (V) in
def body : Set (exponents V) := {ψ | bell n + ψ.1.val ∈ thetas n}

theorem convex_body : Convex ℚ (body V) := (convex_thetas.translate_preimage_right (bell n)).linear_preimage (V.subtype ∘ₗ include' V)

variable (𝓖 V) in
structure Enough : Prop where
  bell : bell n ∈ V
  leg : ζ n ∈ exponents V
  leg' : (ζ n).exponentFieldMirror ∈ exponents V
  big : ∃ S : Finset (exponents V), 0 ∈ S ∧ ↑S ⊆ body V ∧
    ∀ Q, IsPolytope Q → ↑S ⊆ points Q → 0 < Blur.Volume.genericVol 𝓖 fun G => Q (G.comp (exponents V).subtype.toAddMonoidHom)

variable (𝓖) in
theorem exists_enough : ∃ T : Set (Test (Fin n) ℝ), T.Countable ∧ ∀ V : Submodule ℚ _, T ⊆ V → Enough 𝓖 V := by
  classical
  obtain ⟨ι, _, _, φ, big⟩ := Periods.exists_generic_big 𝓖
  refine ⟨{bell n, (ζ n).val, (ζ n).exponentFieldMirror.val} ∪ .range fun i => (Periods.ofTheta (φ i)).val, (Set.toFinite _).countable, fun V s => ?_⟩
  let y (i) : exponents V := ⟨Periods.ofTheta (φ i), s (.inr ⟨i, rfl⟩)⟩
  refine ⟨s (.inl (.inl rfl)), s (.inl (.inr (.inl rfl))), s (.inl (.inr (.inr rfl))), insert 0 (.image y .univ), by simp, ?_, fun Q q l => (big 1 one_pos).trans_le ?_⟩
  · simp only [Finset.coe_insert, Finset.coe_image, Set.insert_subset_iff, Set.image_subset_iff]
    exact ⟨show bell n + 0 ∈ thetas n by rw [add_zero]; exact ⟨Hodge.isTheta_bell, by simp, by rw [← Test.mirror_apply_zero]; simp⟩,
      fun i _ => show bell n + ((φ i).1 - bell n) ∈ thetas n by simp⟩
  rw [Rat.cast_one, one_smul]
  exact Blur.Volume.genericVol_mono 𝓖 (Periods.isPolytope_hull _) (q.comp _) (.of_forall fun c => ciSup_le fun i =>
    l (a := y i) (by simp) ((-c.1.val).comp (exponents V).subtype.toAddMonoidHom))

namespace Enough
variable (h : Enough 𝓖 V) {Q : Val (exponents V) → ℝ}

def base : Val (exponents V) → ℝ := Lower.cube ![⟨_, h.leg⟩, ⟨_, h.leg'⟩]

theorem volume {D} {Y : Numbers (exponents V) D} {c : ℝ} (pos : 0 < c)
    (eq : ∀ P, IsPolytope P → vol Y P = c * vol 𝓖.numbers fun G => P (G.comp (exponents V).subtype.toAddMonoidHom)) :
    ∃ S : Finset (exponents V), 0 ∈ S ∧ ↑S ⊆ body V ∧ ∀ Q, IsPolytope Q → ↑S ⊆ points Q → ∃ c > 0, ∀ t : ℚ, 0 < t →
      Tendsto (fun M : ℕ => vol Y ((t : ℝ) • Q + (M : ℝ) • h.base) / M ^ 2) atTop (𝓝 (c * t ^ (2 * frank n - 2))) := by
  refine h.big.imp fun S => .imp_right <| .imp_right fun big Q q l => ⟨_, mul_pos pos (big Q q l), fun t p => ?_⟩
  have q' := q.comp (exponents V).subtype.toAddMonoidHom
  convert (Blur.Volume.tendsto_genericVol 𝓖 (q'.ratCast_smul p.le)).const_mul c using 2 with M
  · rw [eq ((t : ℝ) • Q + (M : ℝ) • h.base) ((q.ratCast_smul p.le).add ((Lower.isPolytope_cube _).natCast_smul M)), mul_div_assoc]
    congr 3; ext G; simp [base, Lower.cube, seg]
  · simp only [Blur.Volume.genericVol, Chow.of_ratCast_smul q'.toric, smul_pow, mul_smul_comm, map_smul, smul_eq_mul]; ring

theorem exists_hull (q : IsPolytope Q) (sub : points Q ⊆ body V) (M : ℕ) (p : 0 < t) (k : ℚ) : ∃ S : Finset V, (∀ φ ∈ S, φ.1 ∈ degree n (k * t)) ∧
    ∀ ψ ∈ points ((t : ℝ) • Q + (M : ℝ) • h.base), k • (t • ⟨_, h.bell⟩ + include' V ψ) ∈ convexHull ℚ (S : Set V) := by
  have := exists_vertices (E := exponents V) (V := V) (include' V) (t • (⟨Hodge.bell n, h.bell⟩ : V)) q ⟨ζ n, h.leg⟩ ⟨(ζ n).exponentFieldMirror, h.leg'⟩ M p k
  obtain ⟨S, l, hull⟩ := this
  refine ⟨S, fun φ m => ?_, ?_⟩; swap
  · unfold base; with_reducible_and_instances exact hull
  obtain ⟨θ, mθ, a, b, rfl⟩ := l φ m
  refine Set.mem_add.2 ⟨_, Set.smul_mem_smul_set (show Hodge.bell n + θ.1.val ∈ thetas n from sub mθ), _, Submodule.mem_span_pair.2 ⟨k * a, k * b, rfl⟩, ?_⟩
  change _ = k • (t • Hodge.bell n + (t • θ.1.val + (a • (ζ n).val + b • (ζ n).exponentFieldMirror.val)))
  generalize Hodge.bell n = x, θ.1.val = y, (ζ n).val = z, (ζ n).exponentFieldMirror.val = w
  module

end Enough
end FormsAsCovers.Blur.Bridge
