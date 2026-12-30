import Gln.GaussianModel.SteinbergForms.HodgeMetric.FractionRing.SmallDenominators
import Gln.GaussianModel.SteinbergForms.HodgeMetric.FractionRing.GeneralTranslates
import Gln.GaussianModel.SteinbergForms.HodgeMetric.TateLimit.KoszulLeftEnd

noncomputable section
namespace SteinbergForms.Cover
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass RankTwoForms Filter Topology Filling Frac
open Filling.Divisor (poles)

namespace Data
variable {R : Type} [MeanField R] (H : Data R) {k : ℕ} (L : Fin k → H.Line) (x : Fin k → R) (M E : H.Line)

def Exact : Prop := H.IsLine M → H.IsLine E → H.width M ≤ H.width E → ∀ T, ∀ f ∈ H.Hom M (E * ∏ j ∈ T, L j),
  (T = .univ ∨ ∃ k ∉ T, H.InIdeal L x M (E * L k) T (x k * f)) → H.InIdeal L x M E T f

variable {H L x M E}

theorem InIdeal.smul {T f} (g : Laurent.Sym) : H.InIdeal L x M E T f → H.InIdeal (g • L) (g • x) (g • M) (g • E) T (g • f) := fun ⟨c, m, e⟩ =>
  ⟨g • c, fun i h => by simpa [Finset.smul_prod'] using H.smul_hom g (m i h), by simp [e, Finset.smul_sum]⟩

theorem Exact.smul (g : Laurent.Sym) (h : H.Exact L x (g⁻¹ • M) (g⁻¹ • E)) : H.Exact (g • L) (g • x) M E := fun l l' w T f m k => by
  simpa using (h (H.isLine_smul _ l) (H.isLine_smul _ l') (by simpa) T (g⁻¹ • f) (by simpa [Finset.smul_prod'] using H.smul_hom g⁻¹ m)
    (k.imp_right fun ⟨k, a, b⟩ => ⟨k, a, by simpa using b.smul g⁻¹⟩)).smul g

end Data

theorem exists_frame {U : Set Site} (c : U.Countable) : ∃ y : Laurent.Frame, U ⊆ Set.range y := by
  have a : Laurent.Frame := default
  have := (c.union (Set.countable_range a)).to_subtype
  have := ((Set.infinite_range_of_injective a.injective).mono (Set.subset_union_right (s := U))).to_subtype
  obtain ⟨e⟩ : Nonempty (ℕ ≃ ↑(U ∪ Set.range a)) := nonempty_equiv_of_countable
  exact ⟨⟨_, Subtype.val_injective.comp e.injective⟩, fun s m => ⟨e.symm ⟨s, .inl m⟩, by simp⟩⟩

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)]
  {Γ P : Type} [Group Γ] {G : DimGroup} [MulAction G P] {V : Variety K G P} {T : Y.Toric Γ} {v : V.Var}

theorem poles_both (ε : ℝ) : poles n (both ε) = ε • poles n 1 := by rw [← map_smul]; congr; ext; simp

theorem poles_mono : Monotone (poles n) := fun _ _ l => by simp only [Divisor.poles_apply]; gcongr; exact l _

namespace Mapped
variable (φ : Mapped T v) {𝒜 : SteinbergForms.Forms (FieldUltrapower 𝒰 K) (Unit × Fin 2) G.m} (h : v.IsForms 𝒰 𝒜)

theorem inIdeal_iff {k} {L : Fin k → 𝒜.Line} {x : Fin k → Op (FieldUltrapower 𝒰 K)} {s : Finset (Fin k)} {M E f} (m : ∀ i, x i ∈ opsIn 𝒰 v.field) (mf : f ∈ opsIn 𝒰 v.field) :
    (φ.data h).InIdeal L (φ.pull <| x ·) M E s (φ.pull f) ↔ Rows.Spans 𝒜.toLines (fun i : s => E * ∏ j ∈ s.erase i, L j) (x ·) M f := by
  have e {c : s → _} (k : ∀ i, c i ∈ opsIn 𝒰 v.field) : φ.pull (∑ i : s, x i * c i) = ∑ i : s, φ.pull (x i) * φ.pull (c i) :=
    (φ.dominant.pull_sum fun i => mul_mem (m _) (k i)).trans (Finset.sum_congr rfl fun i _ => φ.dominant.pull_mul (m _) (k i))
  refine ⟨fun ⟨c, k, q⟩ => ?_, fun ⟨c, k, q⟩ => ⟨fun i => if k : i ∈ s then φ.pull (c ⟨i, k⟩) else 0, fun i l => (φ.mem_hom h).2 ⟨_, k ⟨i, l⟩, by simp [l]⟩, ?_⟩⟩
  · choose c k r using fun i : s => (φ.mem_hom h).1 (k i i.2)
    exact ⟨c, k, φ.dominant.pull_inj mf (sum_mem fun i _ => mul_mem (m _) (h.field (k i)))
      (q.trans (((e (h.field <| k ·)).trans (by simp only [r]; exact Finset.sum_coe_sort s fun i => φ.pull (x i) * _)).symm))⟩
  · rw [q, e (h.field <| k ·), ← Finset.sum_coe_sort s]; simp

theorem exists_regular (w : Width) (p : w.Pos) (z : 𝒜.Line × Laurent.Frame) :
    ∃ (L : Fin (2 * G.m + 1) → 𝒜.Line) (x : _ → Frac Y 𝒰), (φ.data h).Regular L x ∧ ∀ i, (φ.data h).width (L i) = w ∧ (L i, x i) ⫫ z := by
  obtain ⟨L, x, U, c, basic, pair, ex⟩ := Rows.exists_sequence 𝒜 (n := 2 * G.m + 1) (w := (w ·.2)) (fun k => (p k.2).le) (by simp)
  have m (i) : x i ∈ opsIn 𝒰 v.field := h.field (basic i).2.2.1
  have exact {M E} (d : (L, (φ.pull <| x ·)) ⫫ E) : (φ.data h).Exact L (φ.pull <| x ·) M E := by
    obtain ⟨y, sub⟩ := exists_frame c
    obtain ⟨g, fix, d⟩ := d.exists_copy y
    rw [Prod.smul_mk, Prod.mk.injEq] at fix
    rw [← fix.1, ← fix.2]
    refine .smul g fun l l' w s f hf k => ?_
    obtain ⟨f, mf, rfl⟩ := (φ.mem_hom h).1 hf
    refine (φ.inIdeal_iff h m (h.field mf)).2 (ex _ _ l l' (w ·.2) ((Frame.apart_iff.1 (by simpa using d.smul g⁻¹)).mono (Set.compl_subset_compl.2 sub)) s f mf
      (k.imp_right fun ⟨k, a, b⟩ => ⟨k, a, (φ.inIdeal_iff h m (mul_mem (m k) (h.field mf))).1 ?_⟩))
    rwa [pull, φ.dominant.pull_mul (m k) (h.field mf)]
  obtain ⟨g, d⟩ := exists_apart_copy (fun i => (L i, φ.pull (x i))) z
  replace exact {M E} (d : ∀ i, (g • L i, g • φ.pull (x i)) ⫫ E) := Data.Exact.smul (M := M) (E := E) g (exact (by
    simpa [pi_apart, ← forall_and] using fun i => (d i).smul g⁻¹))
  exact ⟨g • L, g • (φ.pull <| x ·), ⟨fun i => 𝒜.isLine_smul g (basic i).1,
    fun i => by simpa using (φ.data h).smul_hom g ((φ.mem_hom h).2 ⟨_, (basic i).2.2.1, rfl⟩), fun i => by simpa using φ.dominant.isUnit_pull (m i) (basic i).2.2.2,
    fun i j ne => by simpa [φ.pull_apart (m _), apart_comm (y := φ.pull _), apart_comm (y := x j)] using pair ne,
    fun l l' w d a m b => exact d l l' w _ _ m (.inr ⟨_, a, b⟩), fun l l' w d m => exact d l l' w _ _ m (.inl rfl)⟩,
    fun i => ⟨by simp [𝒜.width_smul, basic], d.apply i⟩⟩

variable [V.Generating] (E : T.Ergodic)

abbrev host : Host (Frac Y 𝒰) where
  toData := φ.data h
  d := 2 * (n - 1)
  shifts := (fun u => φ.shift h fun _ => u) '' shifts E
  countable := (countable_shifts E).image _
  spread a b _ e := have ⟨u, m, k⟩ := Frac.spread E a b e
    ⟨_, ⟨u, m, rfl⟩, fun g d θ w => have ⟨c, c', r⟩ := k g d θ w; ⟨_, by simpa using exact_le (const_exact c'), _, by simpa using exact_le (const_exact c), r⟩⟩
  closed k := mem_of_near fun ε e => have ⟨c, m, r, f⟩ := k ε e; ⟨poles n (both ε), by simp, c, m, _, by rw [← map_add]; exact f, r, by simp [e.le]⟩
  saturated {Ψ Z} c k := have := c.to_subtype; by
    simpa using Frac.saturated (E := poles n 1) (by simp [Divisor.Ample]) (by simpa using poles_mono (n := n) zero_le_one) (f := fun f : Z => f.1) (D := fun _ => poles n Ψ)
      fun s ε e => (k (s.map (.subtype _)) (by simp) ε e).imp fun x k => ⟨k.1, fun j m => by simpa [poles_both] using k.2 j (by simpa)⟩
  fraction C _ e := (φ.fraction h C e).imp fun _ k => ⟨k.1, fun η p _ => k.2 η p⟩
  gen_right {L F M} l lF lM d w w' y a := by
    classical
    obtain ⟨k, t, m, a, s⟩ := Rows.exists_spans (𝒜 := 𝒜) l lF lM d (fun k => (w k.2).le) (w' ·.2) a
    refine ⟨Finset.univ.image (φ.pull <| t ·), Finset.forall_mem_image.2 fun i _ => ⟨(φ.mem_hom h).2 ⟨_, m i, rfl⟩, (φ.pull_apart (h.field (m i))).2 (a.apply i)⟩, ?_⟩
    simp only [SetLike.le_def, φ.mem_hom h]
    rintro _ ⟨f, mf, rfl⟩
    obtain ⟨c, mc, rfl⟩ := s f mf
    rw [pull, φ.dominant.pull_sum fun i => mul_mem (h.field (m i)) (h.field (mc i))]
    exact sum_mem fun i _ => φ.dominant.pull_mul (h.field (m i)) (h.field (mc i)) ▸
      Submodule.mul_mem_mul (Submodule.subset_span (by simp)) ((φ.mem_hom h).2 ⟨_, mc i, rfl⟩)
  koszul := ⟨_, _, Data.koszul_of (φ.exists_regular h)⟩

end Mapped
end SteinbergForms.Cover
