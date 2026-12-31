import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.SpreadLaw.FunctionCount
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.SpreadLaw.LimitLaw
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.Kernels

noncomputable section

namespace FormsAsCovers.Blur.Thick.Slides
open Grand GaussianFoundations.Galois Maass Filter Topology Finset 𝔸 FormsAsCovers.Blur.Gauss Lines GaussianFoundations.Lin.Sub
open GaussianFoundations hiding Spot red
open Far hiding res
open GaussianFoundations.Integers (constants)
open GaussianFoundations.Motives (Qbar)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {σ : Type} [Fintype σ] [DecidableEq σ] {β : Set (GL (Fin n) 𝔸)} {γ : GL (Fin n) 𝔸} {C R ε D : ℝ} {S : Set Site}

section
variable {p : Nat.Primes} {𝕜 : Residue (matrices L) p} (Z : Cycle n 𝕜 σ) (v : Spot (matrices L) p) (t : FarTest L n)

def Least (ε : ℝ) (x : σ → Qbar) : Prop := ∃ η < ε, ∀ y, (Z.point x).count (matrices L) t ≤ (Z.point y).count (matrices L) t + η

theorem exists_least (z : 0 < ε) : ∃ x, Least Z t ε x := by
  obtain ⟨x, l⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ x, (Z.point x).count (matrices L) t) (half_pos z))
  exact ⟨x, _, half_lt_self z, fun y => l.le.trans (add_le_add_left (ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => t.value_nonneg ..⟩ y) _)⟩

theorem count_eq {g} (f : IsFresh (S ∪ (levels (matrices L)).sites) g) (o : On S t.coeff) (x) :
    (Z.point x).count (matrices L) t = rk (t.input (Z.model v x) g ⊓ (constants L).incl t.coeff) :=
  (FarPoint.sameCounts_scale _ _ ((p : ℕ) ^ v.level * Z.scale).log t).symm.trans <| .trans (solCount_perm ..).symm <|
    (f.placed t.frame (K := t.kernels (Z.model v x)) fun _ => (levels _).on_model).solCount_eq ((constants L).incl.on o)

theorem member_input (P : Layout Pos (Cond n)) (g : P.Frames → Equiv.Perm Site) (x d : σ → Qbar) : ∃ Y, (line (matrices L)).Member (⋃ a, g a '' (levels (matrices L)).sites)
    ((∑ s, Far.degree Z.g (P.label s).1) * ((p : ℕ) ^ v.level * Z.scale * density Z.g))
    ((∑ s, 2 * (#(vectors Z.g (P.label s).1) / density Z.g) / P.kind (P.frame s)) / ((p : ℕ) ^ v.level * Z.scale)) (fun c => P.input (Z.model v (x + c • d)) g) Y := by
  choose Y m using fun s => Z.exists_member v (P.kind (P.frame s)) (P.label s) x d
  have := density_pos Z.g
  rw [sum_mul, sum_div]
  exact ⟨_, .member_directSumSub fun s => ((m s).perm (g (P.frame s))).mono (Set.subset_iUnion (g · '' _) _) (le_of_eq (by rw [Far.degree]; field_simp)) (le_of_eq (by ring))⟩

include v in
theorem isWide_least : IsWide (Least Z t ε) := fun x ⟨η, l, h⟩ d => by
  obtain ⟨S, c, o⟩ := exists_on t.coeff
  obtain ⟨g, f⟩ := (eventually_isFresh (A := t.Frames) (c.union (levels (matrices L)).finite.countable)).exists
  obtain ⟨T, D, e, Y, m⟩ : ∃ T D e Y, (line (matrices L)).Member T D e _ Y := ⟨_, _, _, member_input Z v t.toLayout g x d⟩
  have z := half_pos (sub_pos.2 l)
  obtain ⟨k, big⟩ := exists_lt_nsmul (sq_pos_of_pos z) (4 * D * e)
  refine Set.not_infinite.1 fun i => ?_
  obtain ⟨s, sub, rfl⟩ := i.exists_subset_card_eq k
  refine (m.card_le_of_point ((constants L).incl t.coeff) z 0 (s := s) fun c k => le_of_not_gt fun lt => sub k ⟨η + (ε - η) / 2, by linarith, fun y => ?_⟩).not_gt (by simpa using big)
  simp only [← count_eq Z v t f o, zero_smul, add_zero] at lt; linarith [h y]
end

def weight (P : Layout Pos (Cond n)) : ℝ := ∑ s, ∫ u, max ((P.label s).1 u) 0

omit [HasField n] in
theorem weight_nonneg (P : Layout Pos (Cond n)) : 0 ≤ weight P := by unfold weight; positivity

omit [HasField n] [Arith L] in
theorem weight_scale (e : FarFormula L n Unit) (ξ : ℝ) : weight (e.scale ξ).toLayout = ξ.exp * weight e.toLayout := by
  simp only [weight, mul_sum, ← MeasureTheory.integral_const_mul, mul_max_of_nonneg _ _ ξ.exp_nonneg, mul_zero]; rfl

variable [NeZero n]

variable (σ) in
structure Spells (B : FarModel L n → L.Sub Unit) (X : (Sht (matrices L) n).Sub Unit) (T : Set Site) (D η : ℝ) : Prop where
  countable : T.Countable
  on (z : Datum L n) : On T (B z.T)
  near {I : Type} (𝒰 : Ultrafilter I) (z : I → Datum L n) (h : Gen L 𝒰 (z · |>.T)) : dist (h.emb X) (ulim 𝒰 fun i => B (z i).T) ≤ η
  thin {r : ℝ} : 0 < r → ∃ h, ∃ 𝓡 ∈ recedingFilter n, ∀ β γ C R, ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ b in batchFilter L σ β γ C R, b.S.Z.g ∈ 𝓡 → ∀ ω, r ≤ 1 - rk (B (pair b ω).T) →
    ∃ 𝒢 q, IsAmple 𝒢 ∧ (∀ ω, right b ω ∈ 𝒢) ∧
      Thin (matrices L) T 𝒢 q (D / r * ((b.S.p : ℕ) * (b.S.p : ℕ) ^ b.v.level)) (h / ((b.S.p : ℕ) ^ b.v.level * b.S.X ^ n)) ε fun x => B (b.S.Z.model b.v x)

theorem Spells.perm {B X T η} (h : Spells σ B (X : (Sht (matrices L) n).Sub Unit) T D η) (g : Equiv.Perm Site) : Spells σ (perm g <| B ·) (perm g X) (g '' T) D η where
  countable := h.countable.image g
  on z := On.image (h.on z) g
  near 𝒰 z k := by
    have : HasLim fun i => B (z i).T := .of_on h.countable fun _ => h.on _
    simpa using h.near 𝒰 z k
  thin p := let ⟨e, 𝓡, m, k⟩ := h.thin p; ⟨e, 𝓡, m, fun β γ C R ε z => (k β γ C R ε z).mono fun _ k m ω l => let ⟨𝒢, q, a, b, t⟩ := k m ω (by simpa using l); ⟨𝒢, q, a, b, t.perm g⟩⟩

set_option maxHeartbeats 800000 in
theorem exists_spells (X : (Sht (matrices L) n).Sub Unit) (e : FarFormula L n Unit) (l : weight e.toLayout < D) : ∃ B T, Spells σ B X T D (Sht.gap X e) := by
  obtain ⟨S, c, x, o⟩ := Site.exists_large ((eventually_on X).and (eventually_on e.rel))
  obtain ⟨g, f⟩ := (eventually_isFresh (A := e.Frames) (c.union (levels (matrices L)).finite.countable)).exists
  refine ⟨(e.eval (constants L).incl · g), S ∪ ⋃ a, g a '' (levels (matrices L)).sites, c.union (Set.countable_iUnion fun _ => (levels _).finite.countable.image _),
    fun z => Class.relImage _ (On.inl ((constants L).incl.on o)) (On.inr (Class.directSumSub_mem _ fun s => On.mono (On.image (z.on ..) _) (Set.subset_iUnion (g · '' _) _))), fun 𝒰 z h => ?_, fun {r} r0 => ?_⟩
  · rw [← h.gap_emb, Formula.gap_eq_of_placed (T := fun a b => ulim 𝒰 fun i => (z i).T a b) (f.placed e.frame fun _ => on_ultralimit (.of_forall fun i => (z i).on ..)) c (h.emb.on x) o]
    simp [Formula.eval, Layout.input, spread, directSumSub₂]
  have D0 := (weight_nonneg _).trans_lt l
  let h := ∑ s, 2 * (Contact.bulk (e.label s).1 + 1) / e.kind (e.frame s)
  have h0 : 0 ≤ h := sum_nonneg fun s _ => by have := (e.kind (e.frame s)).2; have := Contact.bulk_nonneg (e.label s).1; positivity
  refine ⟨3 * h / r, _, ((tendsto_finsetSum univ fun s _ => tendsto_degree (e.label s).1).eventually_le_const l).and
    (eventually_all.2 fun s => Contact.eventually_card_lt (e.label s).1 (lt_add_one _)), fun β γ C R ε ⟨e0, e1⟩ => ?_⟩
  have good (t) := eventually_right (L := L) (σ := σ) (β := β) (γ := γ) (C := C) (R := R) (P := fun S => Least S.Z t (r * ε / 8)) fun S =>
    ⟨_, isWide_least _ (nonempty_of_neBot (residuePlaces S).toFilter).some _, exists_least _ _ (by positivity), fun _ => id⟩
  filter_upwards [good e.domain, good e.kernel] with b u w ⟨deg, card⟩ ω le
  have := b.S.p.2.pos; have := b.S.one_le
  have dom := count_eq b.S.Z b.v e.domain f (Class.map _ o); have ker := count_eq b.S.Z b.v e.kernel f (Class.comap _ o)
  simp only [Hom.map_map, Hom.map_comap] at dom ker
  have least {t x} (k : Least b.S.Z t (r * ε / 8) x) (y) : (b.S.Z.point x).count (matrices L) t ≤ (b.S.Z.point y).count (matrices L) t + r * ε / 8 :=
    let ⟨_, l, k⟩ := k; (k y).trans (by gcongr)
  generalize eq : 1 - rk (e.eval (constants L).incl (pair b ω).T g) = q at le
  have q0 := r0.trans_le le
  have big : r ≤ q * (1 + 3 * (ε / 4)) := by nlinarith
  refine ⟨{x | Least b.S.Z e.domain (r * ε / 8) x ∧ Least b.S.Z e.kernel (r * ε / 8) x}, q * (1 + 3 * (ε / 4)),
    fun x m d => (isWide_least _ b.v _ x m.1 d).and (isWide_least _ b.v _ x m.2 d), fun _ => ⟨u .., w ..⟩,
    Thin.image (ε := ε / 4) ⟨by positivity, by positivity, by positivity, by positivity⟩ (On.inl ((constants L).incl.on o))
      (fun x d => (member_input b.S.Z b.v e.toLayout g x d).imp fun Y m => m.mono Set.subset_union_right ?_ ?_) (fun x m y => ?_) (fun x m => ?_) (by linarith)⟩
  rotate_right 2
  · rw [mul_assoc (_ ^ _), b.S.scale_right, b.S.density_right]; grw [← big, deg]; exact le_of_eq (by field_simp)
  · grw [← big, b.S.scale_right, show ∑ s, _ ≤ h from sum_le_sum fun s _ => by have := (e.kind (e.frame s)).2; grw [card s]]; exact le_of_eq (by field_simp)
  · simp only [← dom, ← ker]; constructor <;> nlinarith [least m.1 y, least m.2 y]
  simp only [Formula.eval, rk_relImage, ← dom, ← ker] at eq ⊢
  have a := least m.1 (right b ω); have a' := least m.2 (right b ω); have k := least (x := right b ω) (u ..) x; have k' := least (x := right b ω) (w ..) x
  have := mul_le_mul_of_nonneg_right le e0.le
  constructor <;> linarith [mul_pos (mul_pos q0 e0) e0, mul_le_of_le_one_right (mul_pos q0 e0).le e1]

abbrev word {K : Lin} [Sited K] {J : Type} (w : List (J × Equiv.Perm Site)) (B : J → K.Sub Unit) : K.Sub Unit := w.foldr (fun l => (perm l.2 (B l.1) ⊔ ·)) ⊥

theorem on_word {K : Lin} [Sited K] {J : Type} {B : J → K.Sub Unit} {T : J → Set Site} (o : ∀ j, On (T j) (B j)) : ∀ w : List (J × Equiv.Perm Site), On (⋃ l ∈ w, l.2 '' T l.1) (word w B)
  | [] => Class.bot _
  | l :: w => by simpa using Class.sup _ (On.inl (On.image (o l.1) l.2)) (On.inr (on_word o w))

omit [Fintype σ] [DecidableEq σ] in
theorem Thin.word {J : Type} {B : J → (σ → Qbar) → L.Sub Unit} {T : J → Set Site} {𝒢 h} {q D : J → ℝ} (t : ∀ j, Thin (matrices L) (T j) 𝒢 (q j) (D j) h ε (B j))
    (w : List (J × Equiv.Perm Site)) (d : (w.map fun l => l.2 '' T l.1).Pairwise Disjoint) :
    Thin (matrices L) (⋃ l ∈ w, l.2 '' T l.1) 𝒢 (w.map (q ·.1)).prod (w.map (D ·.1)).sum (w.length * h) (w.length * ε) fun x => word w (B · x) := by
  induction w with
  | nil => simpa using Thin.bot
  | cons l w ih =>
    rw [List.map_cons, List.pairwise_cons, List.forall_mem_map] at d
    exact (((t l.1).perm l.2).sup (ih d.2) (Set.disjoint_iUnion₂_right.2 d.1)).mono (le_of_eq (by simp)) le_rfl (by simp) (le_of_eq (by simp; ring)) (le_of_eq (by simp; ring))

theorem exists_words {J : Type} [Fintype J] {B : J → FarModel L n → _} {X : J → _} {T : J → _} {D η r : J → ℝ} (s : ∀ j, Spells σ (B j) (X j) (T j) (D j) (η j)) (r0 : ∀ j, 0 < r j) (e0 : 0 < ε) (e1 : ε ≤ 1) :
    ∃ x, ∀ w : List (J × Equiv.Perm Site), (w.map fun l => l.2 '' T l.1).Pairwise Disjoint → ∃ h > 0, ∃ ρ > 0, ∀ β γ C R, ∀ᶠ b in batchFilter L σ β γ C R, ∀ ω, PairMeetsCondition b x ω →
      (∀ j, r j ≤ exc ⊤ (B j (pair b ω).T)) → ∃ 𝒢, ∃ q ≥ ρ, IsAmple 𝒢 ∧ (∀ ω, right b ω ∈ 𝒢) ∧ Thin (matrices L) (⋃ l ∈ w, l.2 '' T l.1) 𝒢 q
        ((w.map fun l => D l.1 / r l.1).sum * ((b.S.p : ℕ) * (b.S.p : ℕ) ^ b.v.level)) (h / ((b.S.p : ℕ) ^ b.v.level * b.S.X ^ n)) ε fun x => word w (B · (b.S.Z.model b.v x)) := by
  choose h 𝓡 mem thin using fun j => (s j).thin (r0 j)
  obtain ⟨H, H0, le⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun j => eventually_ge_atTop (h j))).exists
  refine ⟨({ Classical.arbitrary (GenericityCondition L n) with S := _, mem := prod_mem_prod univ_mem (iInter_mem.2 mem) }, 0), fun w apart => ⟨(w.length + 1) * H, by positivity,
    (w.map (r ·.1)).prod, List.prod_pos (List.forall_mem_map.2 fun _ _ => r0 _), fun β γ C R => ?_⟩⟩
  filter_upwards [eventually_all.2 fun j => thin j β γ C R (ε / (w.length + 1)) ⟨by positivity, (div_le_self e0.le (by simp)).trans e1⟩] with b k ω fair big
  simp only [exc, top_sup_eq, rk_top, Nat.card_unique, Nat.cast_one] at big
  choose 𝒢 q ample good t using fun j => k j (Set.mem_iInter.1 fair.2.1.far.2 j) ω (big j)
  have := b.S.p.2.pos; have := b.S.one_le
  refine ⟨⋂ j, 𝒢 j, _, List.prod_map_le_prod_map₀ _ (q ·.1) (fun _ _ => (r0 _).le) fun l _ => (big _).trans ((t _).rank (good _ ω)).2,
    fun x m d => (eventually_all.2 fun j => ample j x (Set.mem_iInter.1 m j) d).mono fun _ => Set.mem_iInter.2, fun ω => Set.mem_iInter.2 (good · ω),
    (Thin.word (h := H / ((b.S.p : ℕ) ^ b.v.level * b.S.X ^ n)) (fun j => (t j).mono le_rfl (Set.iInter_subset _ j) le_rfl (by grw [le j]) le_rfl) w apart).mono le_rfl le_rfl
      (List.sum_map_mul_right ..).le (by rw [← mul_div_assoc]; gcongr; simp) (by field_simp; simp)⟩

end FormsAsCovers.Blur.Thick.Slides
