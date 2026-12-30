import Gln.GaussianModel.SteinbergForms.Theta.SolutionCounts

noncomputable section
namespace SteinbergForms.Theta
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub

variable {K K' : Lin} [Tensor K] [Tensor K'] {α β : Type} [Finite α] [Finite β] {S : Set Site} {X Z Z' B C : K.Sub Unit}

theorem excess_sup_of_indep₄ (h : Indep X Z) (k : Indep X Z') : exc (X ⊔ Z) (X ⊔ Z') = (1 - rk X) * exc Z Z' := by
  simpa only [pow_unit, sup_comm, mul_comm] using excess_sup_pow₂ h.symm k.symm

theorem sup_inf_indep (h : Indep X Z) (k : Indep X Z') : X ⊔ Z ⊓ Z' = (X ⊔ Z) ⊓ (X ⊔ Z') := by
  simpa only [pow_unit, sup_comm] using inf_sup_pow h.symm k.symm

theorem on_of_perm_le (s : S.Countable) (h : ∀ g : Equiv.Perm Site, (∀ s ∈ S, g s = s) → perm g X ≤ X ∨ X ≤ perm g X) : On S X :=
  (on_iff s).2 fun g f => (h g f).elim (eq_of_le_of_rk_le · (by simp)) fun l => (eq_of_le_of_rk_le l (by simp)).symm

namespace Config
variable (c : Config K (Option α)) (Y : α → K.Sub Unit)

def jets : K.Sub Unit := (c.comap some).sol Y ⊔ c.ker none

theorem perm_jets (g) : perm g (c.jets Y) = (c.move g).jets fun a => perm g (Y a) := by simp [jets, sol]

theorem map_jets (j : SitedFieldEmbedding K K') : j (c.jets Y) = (c.map j).jets fun a => j (Y a) := by simp [jets, sol]

variable {Y} in
theorem on_jets (y : ∀ a, On S (Y a)) : On (c.sites ∪ S) (c.jets Y) := (On _).sup ((c.comap some).on_sol y) (On.inl (c.on _))

@[simp] theorem countIn_move (g) : (c.move g).countIn Y = c.countIn Y := funext fun _ => c.count_move ..
@[simp] theorem mass_move (g) : (c.move g).mass = c.mass := by simp [mass]
@[simp] theorem mass_map (j : SitedFieldEmbedding K K') : (c.map j).mass = c.mass := by simp [mass]
@[simp] theorem mass_nonneg : 0 ≤ c.mass := sub_nonneg.2 (rk_le_one _)
theorem mass_le_one : c.mass ≤ 1 := by simp [mass]
@[simp] theorem fills_move (g) : (c.move g).Fills Y Z ↔ c.Fills Y Z := by simp [Fills]

@[simp] theorem countIn_map (j : SitedFieldEmbedding K K') (Z) : (c.map j).countIn (fun a => j (Y a)) (j Z) = c.countIn Y Z := by
  rw [countIn, countIn, ← c.count_map j]; congr! with a; cases a <;> rfl

theorem countIn_perm (g) (Z) : c.countIn (fun a => perm g (Y a)) (perm g Z) = c.countIn Y Z := by
  rw [countIn, countIn, ← c.count_perm g (·.elim Z Y)]; congr! with a; cases a <;> rfl

@[simp] theorem fills_map (j : SitedFieldEmbedding K K') : (c.map j).Fills (fun a => j (Y a)) (j Z) ↔ c.Fills Y Z := by
  rw [Fills, ← j.map_bot, countIn_map, countIn_map, mass_map, j.rk_eq, Fills]

@[gcongr] theorem countIn_mono (l : Z ≤ Z') : c.countIn Y Z ≤ c.countIn Y Z' := c.count_mono fun a => by cases a <;> simp [l]

@[fun_prop] theorem continuous_countIn : Continuous (c.countIn Y) := c.continuous_count.comp (continuous_pi fun a => by cases a <;> dsimp <;> fun_prop)

theorem countIn_top : c.countIn Y ⊤ = (c.comap some).count Y := (c.count_comap (Y := (·.elim ⊤ Y)) some fun a => by cases a <;> simp).symm

theorem exists_off₂ (Z Z' : K.Sub Unit) : ∃ g, (c.move g).Off Y ∧ On (c.move g).sitesᶜ Z ∧ On (c.move g).sitesᶜ Z' :=
  (c.exists_off (Sum.elim Y ![Z, Z'])).imp fun _ o => ⟨fun a => o (.inl a), o (.inr 0), o (.inr 1)⟩

variable {c Y}

theorem Off.countIn_eq (o : c.Off Y) (z : On c.sitesᶜ Z) : c.countIn Y Z = rk ((c.comap some).sol Y ⊓ (c.ker none ⊔ Z)) := by
  rw [countIn, count_eq (by rintro (_ | a); exacts [z, o a])]; congr 1; ext; simp [Option.forall, and_comm]

theorem Off.countIn_top_sub (o : c.Off Y) (z : On c.sitesᶜ Z) : c.countIn Y ⊤ - c.countIn Y Z = exc (c.jets Y) (c.ker none ⊔ Z) := by
  rw [o.countIn_eq z, o.countIn_eq (On _).top, sup_top_eq, inf_top_eq, ← excess_eq_rank_sub_rank_inf₂, exc, exc, jets]; congr 2; simp [sup_assoc]

theorem Off.countIn_add (o : c.Off Y) (z : On c.sitesᶜ Z) : c.countIn Y Z + exc Z (c.jets Y) = c.countIn Y ⊥ + c.mass * rk Z := by
  have a := o.countIn_top_sub z
  have b := o.countIn_top_sub (On _).bot
  have l : c.ker none ≤ c.jets Y := le_sup_right
  rw [exc, ← sup_assoc, sup_of_le_left l, (On.indep_compl (c.on none) z).rk_sup] at a
  rw [sup_bot_eq, excess_of_ge₂ l] at b
  rw [exc, sup_comm, mass]; linarith

theorem Off.within_iff (o : c.Off Y) (z : On c.sitesᶜ Z) : c.countIn Y Z = c.countIn Y ⊤ ↔ c.jets Y ≤ c.ker none ⊔ Z := by
  rw [← excess_eq_zero₂, ← o.countIn_top_sub z, sub_eq_zero, eq_comm]

theorem Off.fills_iff (o : c.Off Y) (z : On c.sitesᶜ Z) : c.Fills Y Z ↔ Z ≤ c.jets Y := by rw [Fills, ← o.countIn_add z]; simp

theorem Fills.anti (h : c.Fills Y Z) (l : Z' ≤ Z) : c.Fills Y Z' := by
  obtain ⟨g, o, a, b⟩ := c.exists_off₂ Y Z Z'
  rw [← fills_move _ _ g, o.fills_iff] at h ⊢
  exacts [l.trans h, b, a]

theorem Fills.mass_mul_excess_le_count_sub (h : c.Fills Y B) (Z) : c.mass * exc B Z ≤ c.countIn Y ⊤ - c.countIn Y Z := by
  obtain ⟨g, o, b, z⟩ := c.exists_off₂ Y B Z
  rw [← fills_move _ _ g, o.fills_iff b] at h
  rw [← countIn_move _ _ g, o.countIn_top_sub z, ← mass_move _ g, mass, ← excess_sup_of_indep₄ (On.indep_compl (on ..) b) (On.indep_compl (on ..) z)]
  exact excess_mono₃ (sup_le le_sup_right h) le_rfl

theorem Fills.excess_le_reading_of_fills (h : c.Fills Y B) (m : 0 < c.mass) (Z) : exc B Z ≤ c.reading Y Z := (le_div_iff₀' m).2 (h.mass_mul_excess_le_count_sub Z)

variable [Complete K] [Complete K']

theorem fills_iSup {I : Sort*} {Z : I → K.Sub Unit} (h : ∀ i, c.Fills Y (Z i)) : c.Fills Y (⨆ i, Z i) := by
  refine iSup_of_closed (isClosed_eq (by fun_prop) (by fun_prop)) (by simp [Fills, rk_bot]) (fun A B x y => ?_) h
  obtain ⟨g, o, a, b⟩ := c.exists_off₂ Y A B
  rw [← fills_move _ _ g] at x y ⊢
  exact (o.fills_iff ((On _).sup a b)).2 (sup_le ((o.fills_iff a).1 x) ((o.fills_iff b).1 y))

variable (c Y)

@[simp] theorem span_move (g) : (c.move g).span Y = c.span Y := by simp [span]

@[simp] theorem countIn_span : c.countIn Y (c.span Y) = c.countIn Y ⊤ := by
  rw [span, sInf_eq_iInf']
  refine iInf_of_closed (p := fun Z => c.countIn Y Z = c.countIn Y ⊤) (isClosed_eq (by fun_prop) (by fun_prop)) rfl (fun A B x y => ?_) Subtype.prop
  obtain ⟨g, o, a, b⟩ := c.exists_off₂ Y A B
  rw [← countIn_move _ _ g] at x y ⊢
  rw [o.within_iff ((On _).inf a b), sup_inf_indep (On.indep_compl (on ..) a) (On.indep_compl (on ..) b)]
  exact le_inf ((o.within_iff a).1 x) ((o.within_iff b).1 y)

variable {c Y}

theorem span_le : c.span Y ≤ Z ↔ c.countIn Y Z = c.countIn Y ⊤ :=
  ⟨fun l => (c.countIn_mono Y le_top).antisymm (c.countIn_span Y ▸ c.countIn_mono Y l), fun h => sInf_le h⟩

theorem Off.span_le (o : c.Off Y) (z : On c.sitesᶜ Z) : c.span Y ≤ Z ↔ c.jets Y ≤ c.ker none ⊔ Z := Config.span_le.trans (o.within_iff z)

variable (c) in
theorem on_span (y : ∀ a, On S (Y a)) : On S (c.span Y) := by
  obtain ⟨T, s, t, y⟩ := On.exists_countable_family y
  refine On.mono (on_of_perm_le t fun g f => .inr (span_le.2 ?_)) s
  simpa only [On.fixed (y _) f, countIn_span] using c.countIn_perm Y g (c.span Y)

theorem Off.jets_le (o : c.Off Y) : c.jets Y ≤ c.ker none ⊔ c.span Y := (o.span_le (c.on_span o)).1 le_rfl

variable (c Y) in
theorem countIn_sub_le_mass_mul_excess_span (Z) : c.countIn Y ⊤ - c.countIn Y Z ≤ c.mass * exc (c.span Y) Z := by
  obtain ⟨g, o, b, z⟩ := c.exists_off₂ Y (c.span Y) Z
  rw [← countIn_move _ _ g, o.countIn_top_sub z, ← mass_move _ g, mass, ← excess_sup_of_indep₄ (On.indep_compl (on ..) b) (On.indep_compl (on ..) z)]
  exact excess_mono₃ (c.span_move Y g ▸ o.jets_le) le_rfl

variable (c Y) in
theorem reading_le_excess_span (Z) : c.reading Y Z ≤ exc (c.span Y) Z := div_le_of_le_mul₀ c.mass_nonneg (exc_nonneg ..) (mul_comm c.mass _ ▸ c.countIn_sub_le_mass_mul_excess_span Y Z)

theorem Fills.le_span (h : c.Fills Y B) (m : 0 < c.mass) : B ≤ c.span Y :=
  excess_eq_zero₂.1 (le_antisymm (by simpa [reading] using h.excess_le_reading_of_fills m (c.span Y)) (exc_nonneg ..))

theorem span_eq_iSup (s : S.Countable) (d : Disjoint c.sites S) (y : ∀ a, On S (Y a)) (i : IsCompl (c.ker none) C) (o : On Sᶜ C) :
    c.span Y = ⨆ (g : _root_.Equiv.Perm Site) (_ : ∀ s ∈ S, g s = s), perm g (c.jets Y ⊓ C) := by
  have key {Z} (z : On S Z) : c.span Y ≤ Z ↔ c.jets Y ⊓ C ≤ Z := by
    rw [(off_of_disjoint d y).span_le (On.compl z d)]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have e := (On.indep (c.on none) z d).sup_inf (On.indep_compl z o).symm
      rw [i.sup_eq_top, top_inf_eq] at e
      have l : c.ker none ⊔ Z ≤ C ⊓ Z ⊔ c.ker none := sup_le le_sup_right (e.le.trans (sup_le (inf_le_left.trans le_sup_right) le_sup_left))
      grw [h, l, sup_inf_assoc_of_le _ inf_le_left, i.inf_eq_bot]; simp
    · grw [← h, inf_comm, ← sup_inf_assoc_of_le _ (show c.ker none ≤ c.jets Y from le_sup_right), i.sup_eq_top, top_inf_eq]
  refine le_antisymm ((key (on_of_perm_le s fun g f => .inl ?_)).2 (le_iSup₂_of_le 1 (fun _ _ => rfl) (perm_one _).ge)) (iSup₂_le fun g f => ?_)
  · simp only [Emb.map_iSup, ← perm_mul]
    exact iSup₂_le fun h k => le_iSup₂_of_le (g * h) (fun s m => by simp [k s m, f s m]) le_rfl
  · exact On.fixed (c.on_span y) f ▸ (perm g).mono ((key (c.on_span y)).1 le_rfl)

variable (c Y) in
theorem map_span [IsRich K] (j : SitedFieldEmbedding K K') : j (c.span Y) = (c.map j).span fun a => j (Y a) := by
  obtain ⟨S, s, y⟩ := exists_on_family Y
  obtain ⟨g, d⟩ := c.exists_disjoint s
  obtain ⟨C, -, o, i⟩ := rich_top.exists_isCompl_off (X := (c.move g).ker none) auxiliaryOperator_top s (On.compl (on ..) d.symm)
  rw [← span_move c _ g, ← span_move (c.map j) _ g, ← map_move, span_eq_iSup s d y i o,
    span_eq_iSup (c := (c.move g).map j) s d (fun a => j.on (y a)) (isCompl_hom i j.toHom) (j.on o)]
  simp only [Emb.map_iSup, j.map_perm, Hom.map_inf, map_jets]

theorem fills_span_iff {c' : Config K (Option β)} {Y' : β → K.Sub Unit} (s : S.Countable) (d : Disjoint c.sites S) (d' : Disjoint c'.sites S)
    (e : Disjoint c.sites c'.sites) (y : ∀ a, On S (Y a)) (y' : ∀ a, On S (Y' a)) : c'.Fills Y' (c.span Y) ↔ c.jets Y ≤ c.ker none ⊔ c'.jets Y' := by
  have o := off_of_disjoint d y
  rw [(off_of_disjoint d' y').fills_iff (On.compl (c.on_span y) d')]
  refine ⟨fun h => o.jets_le.trans (sup_le_sup_left h _), fun h => (o.span_le (On.compl (c'.on_jets y') (e.union_right d))).2 h⟩

namespace Equiv
variable {c' : Config K (Option α)} (h : c.Equiv c') (Y : α → K.Sub Unit)
include h

omit [Complete K] in
theorem countIn_eq : c.countIn Y = c'.countIn Y := funext fun _ => h id _
omit [Complete K] [Finite α] in
theorem mass_eq : c.mass = c'.mass := by rw [mass, h.rk_ker, mass]
theorem span_eq : c.span Y = c'.span Y := by rw [span, h.countIn_eq, span]
omit [Complete K] in
theorem fills_iff : c.Fills Y Z ↔ c'.Fills Y Z := by rw [Fills, h.countIn_eq, h.mass_eq, Fills]

end Equiv
end SteinbergForms.Theta.Config
