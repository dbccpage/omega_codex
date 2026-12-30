import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Branches.Conjugates
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Family.Lattice

noncomputable section

open Filter hiding map_sup map_inf
open Topology Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy.Branches

variable {Λ : DepthSpace} {G : Ground Λ} {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] {ξ : Grading G.Sub μ} {Ω Ω' : Set X}
  {α β : Type} {slot : α → ℕ} {W : α → G.Sub} (Φ : Word (α × ℕ)) {V T : G.Sub} {b : X → G.Sub}

def ev (slot : α → ℕ) (W : α → G.Sub) (Φ : Word (α × ℕ)) : G.Sub := Φ.eval fun i => (place G (slot i.1) i.2).sub (W i.1)

def reindex (h : α → β) (g : ℕ ↪ ℕ) (Φ : Word (α × ℕ)) : Word (β × ℕ) := Φ.bind fun i => .var (h i.1, g i.2)

theorem ev_inf (Ψ) : ev slot W (Φ.inf Ψ) = ev slot W Φ ⊓ ev slot W Ψ := rfl

theorem ev_sup (Ψ) : ev slot W (Φ.sup Ψ) = ev slot W Φ ⊔ ev slot W Ψ := rfl

theorem ev_reindex {h : α → β} (f : ℕ ↪ ℕ) {g : ℕ ↪ ℕ} {slot' : β → ℕ} {W' : β → G.Sub} (eq : ∀ a, W' (h a) = W a)
    (same : ∀ a, slot' (h a) = f (slot a) ∨ IsRight (W a)) : ev slot' W' (reindex h g Φ) = (move G f g).sub (ev slot W Φ) := by
  simp only [ev, reindex, Word.eval_bind, Word.map_eval, move_place, Word.eval, eq]
  exact Φ.eval_congr fun a _ => (same a.1).elim (fun h => by rw [h]) fun h => h _ _ _

theorem on_ev : G.IsSupportedOnFactors (univ : Set (ℕ ⊕ ℕ)) (ev slot W Φ) :=
  Φ.eval_induction Ground.on_bot Ground.on_top .sup .inf fun _ _ => on_placed trivial trivial

theorem algebraic_ev {P : PrimeDepths Λ} {𝓠 : Filter ℕ} [IsThick 𝓠] {W : ℝ → α → G.Sub}
    (h : ∀ a e, Algebraic P ⊤ 𝓠 fun u => (place G (slot a) e).sub (W u a)) : Algebraic P ⊤ 𝓠 fun u => ev slot (W u) Φ := by
  induction Φ with
  | var a => exact h _ _
  | bot => exact .bot
  | top => exact .top
  | sup _ _ a b => exact a.sup b
  | inf _ _ a b => exact a.inf b

theorem isIntegral_ev (s : ℕ) {w : X → α → G.Sub}
    (h : ∀ a, slot a = s ∧ IsBranching ξ (W a) (w · a) ∨ (slot a ≠ s ∨ IsRight (W a)) ∧ ∀ x, w x a = W a) :
    IsIntegral {(.inl s : ℕ ⊕ ℕ)} (ξ.read (atSample G s).sub) (ev slot W Φ) fun x => ev slot (w x) Φ := by
  have on (Ω) : G.IsSupportedOnFactors {(.inl s : ℕ ⊕ ℕ)} (ξ.read (atSample G s).sub (by simp) Ω) := on_atSample rfl
  induction Φ with
  | var a =>
    obtain ⟨rfl, k⟩ | ⟨other, eq⟩ := h a.1
    · exact k.isIntegral _ _
    · simp only [ev, Word.eval, eq]
      exact .const on (other.elim (fun ne => on_placed (by simpa) (by simp)) fun h => h.on (by simp))
  | bot => exact .const on Ground.on_bot
  | top => exact .const on Ground.on_top
  | sup _ _ a b => exact (a.sup_and_inf b).1
  | inf _ _ a b => exact (a.sup_and_inf b).2

theorem isAndOr_val {Y I : Type} [TopologicalSpace Y] [Nonempty I] (slot : α → ℕ) {W : I → Y → α → G.Sub} (h : ∀ u y a, IsRight (W u y a)) :
    IsAndOr {f : Y → ℝ | Continuous f ∧ ∃ Φ, ∀ u y, val (ev slot (W u y) Φ) = f y} := by
  have eq (g Φ u y) : ev slot (W u y) (reindex id g Φ) = (move G g g).sub (ev slot (W u y) Φ) :=
    ev_reindex Φ g (fun _ => rfl) fun _ => .inr (h _ _ _)
  have mul (Φ Ψ u y) := val_move_inf (f := IndexRelabelling.even) (f' := IndexRelabelling.odd) (by intro _ _; simp; omega)
    (on_ev (slot := slot) (W := W u y) Φ) (on_ev (slot := slot) (W := W u y) Ψ)
  refine ⟨fun _ h => h.1, fun f ⟨_, Φ, h⟩ y => h (Classical.arbitrary _) y ▸ ⟨CompleteMetricLattice.val_nonneg _, val_le_one' _⟩,
    ⟨continuous_const, .bot, fun _ _ => CompleteMetricLattice.val_bot⟩, ⟨continuous_const, .top, fun _ _ => val_top_ground⟩, ?_, ?_⟩ <;>
    rintro f ⟨cf, Φ, hf⟩ g ⟨cg, Ψ, hg⟩
  · exact ⟨cf.mul cg, .inf (reindex id IndexRelabelling.even Φ) (reindex id IndexRelabelling.odd Ψ), fun u y => by rw [ev_inf, eq, eq, mul, hf, hg]; rfl⟩
  · refine ⟨continuous_const.sub ((continuous_const.sub cf).mul (continuous_const.sub cg)),
      .sup (reindex id IndexRelabelling.even Φ) (reindex id IndexRelabelling.odd Ψ), fun u y => ?_⟩
    rw [ev_sup, eq, eq, eq_sub_of_add_eq (val_sup_add_val_inf ..), mul]
    simp only [Embedding.val_sub, hf, hg, Pi.sub_apply, Pi.mul_apply, Pi.one_apply]; ring

def ev₂ (V T : G.Sub) (Φ : Word (Bool × ℕ)) : G.Sub := ev Bool.toNat (cond · T V) Φ

theorem IsBranching.isIntegral_left (h : IsBranching ξ V b) (T Φ) :
    IsIntegral {(.inl 0 : ℕ ⊕ ℕ)} (ξ.read (atSample G 0).sub) (ev₂ V T Φ) fun x => ev₂ (b x) T Φ :=
  isIntegral_ev Φ 0 fun | false => .inl ⟨rfl, h⟩ | true => .inr ⟨.inl (by simp), fun _ => rfl⟩

theorem IsBranching.isIntegral_right (h : IsBranching ξ V b) (T Φ) :
    IsIntegral {(.inl 1 : ℕ ⊕ ℕ)} (ξ.read (atSample G 1).sub) (ev₂ T V Φ) fun x => ev₂ T (b x) Φ :=
  isIntegral_ev Φ 1 fun | true => .inl ⟨rfl, h⟩ | false => .inr ⟨.inl (by simp), fun _ => rfl⟩

theorem val_ev₂_inf (h : IsRight T) : val (ev₂ V T (.inf (.var (false, 0)) (.var (true, 0)))) = val (V ⊓ T) := by
  rw [← (place G 0 0).val_sub (V ⊓ T), map_inf, h 0 1]; rfl

theorem val_ev₂_sup (h : IsRight T) : val (ev₂ V T (.sup (.var (false, 0)) (.var (true, 0)))) = val (V ⊔ T) := by
  rw [← (place G 0 0).val_sub (V ⊔ T), map_sup, h 0 1]; rfl

def ev₁ (V : G.Sub) (b : X → G.Sub) (Φ : Word (Option X × ℕ)) : G.Sub := ev (fun _ => 0) (Option.elim · V b) Φ

variable {F : ℝ → G.Sub} {b : ℝ → X → G.Sub} {ε : ℝ} (h : ∀ u, IsBranching ξ (F u) (b u)) (const : ∀ u, val (F u) = val (F 0))
include h const

theorem exists_word_event (hΩ : MeasurableSet Ω) (pos : 0 < ε) : ∃ Φ, ∀ u, dist (ev₁ (F u) (b u) Φ) ((atSample G 0).sub (ξ Ω)) ≤ ε := by
  have p : 0 < ε / 4 := by positivity
  have inner {Ω : Set X} (hΩ : MeasurableSet Ω) : ∃ C ⊆ Ω, IsClosed C ∧ μ.real (Ω \ C) ≤ ε / 4 :=
    (hΩ.exists_isClosed_diff_lt (measure_ne_top μ _) (ENNReal.ofReal_pos.2 p).ne').imp fun _ h =>
      ⟨h.1, h.2.1, ENNReal.toReal_le_of_le_ofReal p.le h.2.2.le⟩
  obtain ⟨C, sub, hC, m⟩ := inner hΩ
  obtain ⟨C', sub', hC', m'⟩ := inner hΩ.compl
  obtain ⟨f, ⟨-, Φ, hΦ⟩, f1, f0⟩ := (isAndOr_val (fun _ => 0) (W := fun u x (a : Option X) => a.elim (b u x) (b u))
    (by rintro u x (_ | _) <;> exact (h u).isRight _)).exists_separating hC.isCompact hC'.isCompact (fun x hx y hy =>
      ⟨fun z => val (F 0) - dist z x / 2, ⟨by fun_prop, .inf (.var (none, 0)) (.var (some x, 0)), fun u z => by
        simp only [← const u, ← (h u).val_inf]
        rw [← (place G 0 0).val_sub (_ ⊓ _), map_inf]; rfl⟩, by
        simpa using fun e : y = x => sub' hy (e ▸ sub hx)⟩) _ p
  refine ⟨Φ, fun u => ?_⟩
  have I : IsIntegral {(.inl 0 : ℕ ⊕ ℕ)} (ξ.read (atSample G 0).sub) (ev₁ (F u) (b u) Φ) fun x => ev₁ (b u x) (b u) Φ :=
    isIntegral_ev Φ 0 fun | none => .inl ⟨rfl, h u⟩ | some _ => .inr ⟨.inr ((h u).isRight _), fun _ => rfl⟩
  have a := I.relVal_event_le hC.measurableSet p.le fun x hx => by rw [ev₁, hΦ]; exact f1 x hx
  have c := I.relVal_compl_le hC'.measurableSet p.le fun x hx => by rw [ev₁, hΦ]; exact f0 x hx
  have t := relVal_triangle ((atSample G 0).sub (ξ Ω)) ((atSample G 0).sub (ξ C)) (ev₁ (F u) (b u) Φ)
  have t' := relVal_triangle (ev₁ (F u) (b u) Φ) ((atSample G 0).sub (ξ C'ᶜ)) ((atSample G 0).sub (ξ Ω))
  rw [Embedding.relVal_sub, ξ.relVal_eq hΩ hC.measurableSet] at t
  rw [Embedding.relVal_sub, ξ.relVal_eq hC'.measurableSet.compl hΩ, show C'ᶜ \ Ω = Ωᶜ \ C' from inter_comm ..] at t'
  rw [read_apply] at a c
  rw [dist_eq_relVal_add_relVal]; linarith

theorem exists_word_distance {A B A' B' : Set X} (hA : IsClosed A) (hB : IsClosed B) (hA' : IsClosed A') (hB' : IsClosed B')
    (disjoint : Disjoint (image2 dist A B) (image2 dist A' B')) (pos : 0 < ε) : ∃ Φ, ∀ u,
      relVal ((atSample G 0).sub (ξ A) ⊓ (atSample G 1).sub (ξ B)) (ev₂ (F u) (F u) Φ) ≤ ε ∧
      relVal (ev₂ (F u) (F u) Φ) ((atSample G 0).sub (ξ A'ᶜ) ⊔ (atSample G 1).sub (ξ B'ᶜ)) ≤ ε := by
  obtain ⟨f, ⟨-, Φ, hΦ⟩, f1, f0⟩ := (isAndOr_val Bool.toNat (W := fun u (x : X × X) a => cond a (b u x.2) (b u x.1))
    (by rintro u x (_ | _) <;> exact (h u).isRight _)).exists_separating (hA.prod hB).isCompact (hA'.prod hB').isCompact
    (fun x hx y hy => (disjoint.ne_of_mem (mem_image2_of_mem hx.1 hx.2) (mem_image2_of_mem hy.1 hy.2)).lt_or_gt.elim
      (fun lt => ⟨fun z => val (F 0) - dist z.1 z.2 / 2, ⟨by fun_prop, _, fun u z =>
        (val_ev₂_inf ((h u).isRight _)).trans (by rw [(h u).val_inf, const])⟩, by simp only; linarith⟩)
      fun lt => ⟨fun z => val (F 0) + dist z.1 z.2 / 2, ⟨by fun_prop, _, fun u z =>
        (val_ev₂_sup ((h u).isRight _)).trans (by rw [(h u).val_sup, const])⟩, by simp only; linarith⟩) _ pos
  have eq (u x y) : val (ev₂ (b u x) (b u y) Φ) = f (x, y) := hΦ u (x, y)
  refine ⟨Φ, fun u => ⟨?_, ?_⟩⟩
  · exact ((h u).isIntegral_left _ Φ).relVal_inf_le_of_forall (on_atSample (by simp)) hA.measurableSet pos.le fun x hx =>
      ((h u).isIntegral_right _ Φ).relVal_event_le hB.measurableSet pos.le fun y hy => eq u x y ▸ f1 (x, y) ⟨hx, hy⟩
  · exact ((h u).isIntegral_left _ Φ).relVal_sup_le_of_forall (on_atSample (by simp)) hA'.measurableSet pos.le fun x hx =>
      ((h u).isIntegral_right _ Φ).relVal_compl_le hB'.measurableSet pos.le fun y hy => eq u x y ▸ f0 (x, y) ⟨hx, hy⟩

end FontaineMazurTheory.Monodromy.Branches
