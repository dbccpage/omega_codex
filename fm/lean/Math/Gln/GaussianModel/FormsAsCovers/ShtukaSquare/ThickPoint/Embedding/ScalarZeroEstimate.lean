import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.Embedding.Contacts
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.Embedding.GaussNorm
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.Embedding.GeneratedSquare
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.SquareTower

noncomputable section

namespace FormsAsCovers.Blur.Thick.Embed
open Grand GaussianFoundations.Galois GaussianFoundations.Laurent Filter Topology FormsAsCovers.Blur.True
open GaussianFoundations hiding red
open QuaternionForms hiding red ulim
open Grand.Variety (late emb Consts algebraAlong)
open FormsAsCovers.Blur.Contact (value)
open FormsAsCovers.Blur.Dense (SquareField)
open scoped Grand.Volume

theorem IsUnits.diagonal {R N : Type} [OpField R] [Fintype N] [DecidableEq N] {e : N → N → R} (h : IsUnits e) {u : N → R} (c : ∀ a b x, Commute (e a b) (u x)) {f : R}
    (k : ∀ a b, Commute (e a b) f) (a b) : (∑ x, e x x * u x) * (e a b * f) = e a b * (u a * f) ∧ e a b * f * ∑ x, e x x * u x = e a b * (f * u b) := by
  simp [Finset.sum_mul, Finset.mul_sum, (c ..).symm.mul_mul_mul_comm, (k ..).symm.mul_mul_mul_comm, h.mul]

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {β : Set (Diagonal.Label n)} {μ : Law L n} {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)}
  {V : Submodule ℚ (Grand.Test (Fin n) ℝ)} {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A} {Q : HodgeSquare M}

local notation "𝕊" => Sht (matrices L) n
local notation "𝔽" => Op (Sht (matrices L) n)
local notation "𝕪" => OpHom.ofFEmb (SquareField.fst L n)
local notation "𝕩" => OpHom.ofFEmb (SquareField.snd L n)

structure Extends (t : Touch L n) (z : Op (SquareField L n) →ₒ t.E) : Prop where
  left : ∀ a, z (𝕪 a) = value t.y a
  right : ∀ a, z (𝕩 a) = value t.x a

theorem extends_values {t : Touch L n} {φ : SitedFieldEmbedding (SquareField L n) (lin t.E)} (h : φ.comp (SquareField.fst L n) = t.y ∧ φ.comp (SquareField.snd L n) = t.x) : Extends t (values φ) :=
  ⟨fun a => by simp only [← h.1, ← values_apply, values, OpHom.comp_apply, OpHom.ofFEmb_comp], fun a => by simp only [← h.2, ← values_apply, values, OpHom.comp_apply, OpHom.ofFEmb_comp]⟩

variable [Algebra ℚ (Op (SquareField L n))]

set_option maxHeartbeats 800000 in
theorem exists_extension (gen : Q.IsGenerated) : ∃ χ : ℕ → V × V → ℚ, IsGenericChar late χ ∧
    (∀ (S : Type) [Fintype S] (k : S → V × V) (a b : S → 𝔽), Tendsto (fun i => ‖∑ s, χ i (k s) • (𝕪 (a s) * 𝕩 (b s))‖) late
      (𝓝 ‖∑ s, Q.y (M.x (k s).1 * emb 𝔽 _ (a s)) * Q.x (M.x (k s).2 * emb 𝔽 _ (b s))‖)) ∧
    ∀ t z₀, Extends t z₀ → ∃ (F : Type) (_ : VField F) (z : Q.F →ₒ F), Q.pair.IsContact z t.label ∧ ∀ (S : Type) [Fintype S] (k : S → V × V) (a b : S → 𝔽),
      LawTo (late : Filter ℕ) (fun i => z₀ (∑ s, χ i (k s) • (𝕪 (a s) * 𝕩 (b s)))) (z (∑ s, Q.y (M.x (k s).1 * emb 𝔽 _ (a s)) * Q.x (M.x (k s).2 * emb 𝔽 _ (b s)))) := by
  have := M.countable
  let _ := algebraAlong ℚ (emb (Sht.Ground L n) 𝔽)
  obtain ⟨_, _, w, cone, hy, hx⟩ := gen
  obtain ⟨χ, h⟩ := exists_isGenericChar (V × V)
  have term (k : V × V) (a b) : Q.y (M.x k.1 * emb 𝔽 _ a) * Q.x (M.x k.2 * emb 𝔽 _ b) = w k * emb _ Q.F (𝕪 a * 𝕩 b) := by
    simp only [map_mul, hy.1, hy.2, hx.1, hx.2]
    rw [((cone.scalar _).commute _).symm.mul_mul_mul_comm, ← w.map_add_eq_mul, k.fst_add_snd]
  simp only [term]
  refine ⟨χ, h, fun S _ k a b => tendsto_values h cone .., fun t z₀ e => ?_⟩
  obtain ⟨F, _, Λ, -⟩ := exists_lim late fun _ => t.E
  have int (q) : 0 ≤ v (z₀ (algebraMap ℚ _ q)) := (t.isContact.right.v_nonneg (algebraMap ℚ 𝔽 q)).trans_eq
    (congrArg v ((e.right _).symm.trans (congrArg z₀ ((𝕩).toRingHom.map_rat_algebraMap q))))
  obtain ⟨z, val⟩ := exists_gauss Λ h cone int
  let d : t.E →ᵥ F := Λ.emb fun _ => .id t.E
  have side {y : M.X.F →ₒ Q.F} {j : 𝔽 →ₒ Op (SquareField L n)} {p : SitedFieldEmbedding 𝕊 (lin t.E)} (f : V →+ V × V) (inj : Function.Injective f) (exact : Contact.Exact p) (e : ∀ a, z₀ (j a) = value p a)
      (k : (∀ a, y (emb 𝔽 _ a) = emb _ Q.F (j a)) ∧ ∀ v, y (M.x v) = w (f v)) : (∀ s, 0 ≤ v (z (y s))) ∧ (linEmb (z.comp y)).comp (HodgeSquare.incl M) = (linEmb d.toOpHom).comp p := by
    refine ⟨integral_of_gauss Λ (generic_comp h inj) M.cone (z := z₀.comp j) (φ := z.comp y) (fun a => (exact.v_nonneg a).trans_eq (congrArg v (e a).symm)) fun u a => ?_,
      OpHom.ofFEmb_bijective.1 (OpHom.ext fun a => Op.graph_inj.1 ?_)⟩
    · simp only [OpHom.comp_apply]; rw [map_mul y, k.1, k.2, val]; simp only [map_rat_smul j]
    have eq : z.comp y (emb 𝔽 _ a) = d.toOpHom (value p a) := by rw [OpHom.comp_apply, k.1, ← e]; simpa [h.zero] using! val 0 (j a)
    simp only [graph_ofFEmb, SitedFieldEmbedding.comp_apply]
    rw [show HodgeSquare.incl M a.graph = (toOp _ (emb _ M.X.F a)).graph by simp [HodgeSquare.incl], ← Contact.graph_value p, linEmb_graph, linEmb_graph, eq]
  obtain ⟨left, ey⟩ := side (.inl V V) (Prod.mk_left_injective 0) (exact_y t) e.left hy
  obtain ⟨right, ex⟩ := side (.inr V V) (Prod.mk_right_injective 0) t.isContact.right e.right hx
  refine ⟨F, ‹_›, z, ⟨left, right, ?_⟩, fun S _ k a b => ?_⟩
  · have := t.isContact.flow 0 (φ := d.toOpHom) (by simpa using d.scales)
    rw [show Sht.flow (matrices L) n 0 = .id _ from SitedFieldEmbedding.ext fun _ _ _ => by simp] at this
    change Contact.IsContact (((linEmb (z.comp Q.y)).comp (HodgeSquare.incl M)).comp _) ((linEmb (z.comp (emb M.X.F Q.F))).comp (HodgeSquare.incl M))
    rw [ey, ex]; exact this
  · simp only [map_sum, val, ← Λ.map_sum fun _ _ => tight_smul int ..]
    exact Λ.lawTo (.sum fun _ _ => tight_smul int ..)

variable {E W : Type} [AddCommGroup E] [AddCommGroup W] [Module ℚ W] {𝓒 : Volume.Counter (Op (ground 𝓖).k.lin) (Op (Sht (matrices L) n)) late} (𝓜 : Volume.Monos E 𝓒)

def SmallUnderUnits (η : ℝ) {S : Type} (k : S → E) (a : S → 𝔽) : Prop := ∀ (ι : Type) [Fintype ι] (s : ι → S) (u : ι → ℕ → 𝔽), (∀ p, 𝓜.Mono (k (s p)) (u p)) → (∀ p i, u p i ⫫ a (s p)) →
  ∃ i, ((ground 𝓖).fibre 𝓖).smallness.TinySet η (.range fun p => u p i * a (s p))

set_option maxHeartbeats 800000 in
theorem exists_precision (sharp : μ.IsSharp 𝓖) (within : μ.Within β) (compact : IsCompact β) : ∃ η > 0, ∀ (χ : ℕ → W → ℚ) (π : W →+ E) (S : Type) [Fintype S] (k : S → W) (a b : S → 𝔽),
    IsGenericChar late χ → SmallUnderUnits 𝓜 η (π <| k ·) a → (∀ᶠ i in late, 1 - η ≤ ‖∑ s, χ i (k s) • (𝕪 (a s) * 𝕩 (b s))‖) →
      ∃ t z, Extends t z ∧ t.label ∈ β ∧ ∀ᶠ i in late, 1 / 3 ≤ rks (1 / 2) (z (∑ s, χ i (k s) • (𝕪 (a s) * 𝕩 (b s)))) := by
  obtain ⟨η, q, h⟩ := sharp (1 / 8) (by norm_num)
  refine ⟨η / 2, half_pos q, fun χ π S _ k a b gen slim big => ?_⟩
  let _ := algebraAlong ℚ (OpHom.ofFEmb ((Sht.consts (matrices L) n).incl.codRestrict (ground 𝓖).k fun _ _ X => (ground 𝓖).const (SubField.incl_mem _ X)) : Sht.Ground L n →ₒ _)
  obtain ⟨N, ι, _, _, _, w, e, r, c, s, units, apart, shift, low, high⟩ := exists_toeplitz gen ((𝕩).comp (emb (Op (ground 𝓖).k.lin) 𝔽)) k (fun s => 𝕪 (a s) * 𝕩 (b s)) (half_pos q)
  obtain ⟨u, u', mono, mono', inv, off⟩ : ∃ u u' : N → ℕ → 𝔽, (∀ x, 𝓜.Mono (π (w x)) (u x)) ∧ (∀ x, 𝓜.Mono (-π (w x)) (u' x)) ∧ (∀ x i, u' x i * u x i = 1) ∧
      ∀ x i, (a, e, b) ⫫ u x i ∧ (a, e, b) ⫫ u' x i := by
    choose u m using fun x => 𝓜.exists_mono (π (w x))
    choose u' m' _ inv using fun x => 𝓜.inv (m x)
    obtain ⟨g, d⟩ := exists_apart_copy (u, u') (a, e, b)
    obtain ⟨d, d'⟩ := apart_prod.1 d.symm
    exact ⟨g • u, g • u', fun x => 𝓜.copy (m x) fun _ => g, fun x => 𝓜.copy (m' x) fun _ => g, fun x i => by simp only [Pi.smul_apply, ← smul_mul', show u' x i * u x i = 1 from congrFun (inv x) i, smul_one],
      fun x i => ⟨((d.symm.apply x).apply i).symm, ((d'.symm.apply x).apply i).symm⟩⟩
  obtain ⟨i, tiny⟩ := slim ι s (fun p => u (r p) * u' (c p)) (fun p => by simpa [shift] using 𝓜.mul (mono (r p)) (mono' (c p)))
    fun p i => ((apart_prod.1 (off (r p) i).1.symm).1.symm.apply _).symm.mul ((apart_prod.1 (off (c p) i).2.symm).1.symm.apply _).symm
  have same (c) : 𝕪 (emb (Op (ground 𝓖).k.lin) 𝔽 c) = 𝕩 (emb _ 𝔽 c) :=
    Op.graph_inj.1 (by simpa only [graph_ofFEmb] using SquareField.isSquare.same ((Volume.const_iff (ground 𝓖).k).2 ⟨c, rfl⟩))
  replace units : IsUnits fun x y => 𝕩 (emb _ 𝔽 (e x y)) := units.map ((𝕩).comp (emb _ 𝔽)).toRingHom
  simp only [OpHom.comp_apply] at apart low high
  have comm {u : 𝔽} (d : (a, e, b) ⫫ u) (x y) : Commute (𝕩 (emb _ 𝔽 (e x y))) (𝕪 u) :=
    same _ ▸ (((emb _ 𝔽).apart_iff.2 (((apart_prod.1 (apart_prod.1 d.symm).2).1.symm.apply x).apply y)).commute.map 𝕪)
  have c₁ (x y o) := comm (off o i).1 x y; have c₂ (x y o) := comm (off o i).2 x y
  obtain ⟨D, D', one, eq⟩ : ∃ D D' : 𝔽, 𝕪 D' * 𝕪 D = 1 ∧
      ∑ p, 𝕪 (u (r p) i * u' (c p) i * a (s p)) * 𝕩 (b (s p) * emb _ 𝔽 (e (r p) (c p))) = 𝕪 D * (∑ p, 𝕩 (emb _ 𝔽 (e (r p) (c p))) * (𝕪 (a (s p)) * 𝕩 (b (s p)))) * 𝕪 D' := by
    refine ⟨∑ x, emb _ 𝔽 (e x x) * u x i, ∑ x, emb _ 𝔽 (e x x) * u' x i, ?_⟩
    simp only [map_sum, map_mul, same]
    constructor
    · rw [Finset.mul_sum]; simp only [(units.diagonal c₂ (c₁ · · _) ..).1]; simpa only [← map_mul 𝕪, inv, map_one, mul_one] using units.sum
    rw [Finset.mul_sum (ι := ι), Finset.sum_mul (ι := ι)]; refine Finset.sum_congr rfl fun p _ => ?_
    have f (x y) := (apart x y (s p)).commute
    obtain ⟨x, y⟩ := apart_prod.1 (off (c p) i).2.symm
    have : Commute (𝕪 (a (s p)) * 𝕩 (b (s p))) (𝕪 (u' (c p) i)) := ((x.symm.apply _).commute.map 𝕪).mul_left
      ((𝕩).apart_iff.2 (((𝕪).apart_iff.2 (apart_prod.1 y).2).symm.apply _)).commute
    rw [(units.diagonal c₁ f ..).1, (units.diagonal c₂ (fun x y => (c₁ x y _).mul_right (f x y)) ..).2, (((c₁ ..).mul_right (f ..)).mul_right (c₂ ..)).eq, this.right_comm]
    simp only [mul_assoc]
  obtain ⟨t, mem, good, φ, embeds⟩ := exists_embeds sharp within compact <| le_trans (by norm_num) <| h (1 / 2) one_half_pos ι (fun p => u (r p) i * u' (c p) i * a (s p))
    (fun p => b (s p) * emb _ 𝔽 (e (r p) (c p))) ((tinySet_flow _ (t := (1 / 2)⁻¹) (by norm_num) tiny).mono (by norm_num; linarith)) <| by
      refine le_trans (by linarith) ((low _ big).trans ?_)
      rw [eq]; generalize ∑ p, 𝕩 (emb _ 𝔽 (e (r p) (c p))) * (𝕪 (a (s p)) * 𝕩 (b (s p))) = τ
      exact le_of_eq_of_le (by simp only [mul_assoc, one, mul_one]; rw [← mul_assoc, one, one_mul]) ((rank_mul_le_right (𝕪 D') _).trans (rank_mul_le_left _ (𝕪 D)))
  have ext := extends_values embeds
  generalize values φ = z at ext
  refine ⟨t, z, ext, mem, (Ultrafilter.eventually_not.2 fun few => ?_).mono fun _ => le_of_not_ge⟩
  have int (a) : 0 ≤ v (z (𝕪 a)) := ext.left a ▸ (exact_y t).v_nonneg a
  simp only [← ext.left, ← ext.right, ← map_mul z, ← map_sum z] at good
  rw [eq, map_mul, map_mul] at good
  exact absurd (good.trans ((rks_mul_int_le (int _) ..).trans ((rks_int_mul_le (int _) ..).trans (high z (fun _ => ext.right _ ▸ t.isContact.right.v_nonneg _) _ _ few)))) (by norm_num)

end FormsAsCovers.Blur.Thick.Embed
