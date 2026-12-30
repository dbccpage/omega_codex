import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Piece
import Gln.GaussianModel.RationalPoints.Scalars.Matrix
import Gln.GaussianModel.Foundations.Ultralimits.Diagonal

noncomputable section
namespace GaussianFoundations

def Spec.embOf {K K' : Lin} [Ranked K] [Ranked K'] (ψ : Spec K K')
    (h : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : K.Sub ι) (Y : K.Sub κ), ψ X ⊓ (ψ Y).comap f ≤ ψ (X ⊓ Y.comap f)) : Emb K K' where
  toLax := ψ.toLax
  rk_eq := ψ.rk_eq
  map_comap f Y := (ψ.comap_le ..).antisymm (by simpa using h f ⊤ Y)
  map_map f X := (eq_of_le_of_rk_le (ψ.map_le ..) (by
    have := rk_mono (h f X ⊥)
    rw [ψ.map_bot, ψ.rk_eq] at this
    linarith [rk_exact f X, rk_exact f (ψ X), ψ.rk_eq X, ψ.rk_eq (X.map f)])).symm

namespace Points.Construction.Flat.Stages.Limit
open Lin.Sub Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {U U' : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [AddCommGroup U'] [Module ℝ U'] [ShiftRightModule c.spectrum U'] {I I' ι κ α : Type} [Finite ι] [Finite κ] [Finite α]
  {k : Type} [Field k] [Module k L.M] [Scalars k L] {K K' : Lin} [Ranked K] [Module k K.M] [Linear k K] [Ranked K'] [Module k K'.M] [Linear k K']
  {W : Stages c U I} {W' : Stages c U' I'} {𝒰 : Ultrafilter I} {𝒰' : Ultrafilter I'} {Λ : W.Limit 𝒰 k K} {X X' : W.Family ι} {Y Y' : K.Sub ι}

namespace To
variable (h : Λ.To X Y) (h' : Λ.To X' Y')
include h

protected theorem has : W.Has X := Λ.has h
protected theorem tendsto_rk : Tendsto (fun n => (W n).rk (X n)) 𝒰 (𝓝 (rk Y)) := Λ.tendsto_rk h
theorem of_eq (e : ∀ n j, X n j = X' n j) : Λ.To X' Y := funext₂ e ▸ h
protected theorem limit_scalarMap_sup_bot (f : Matrix κ ι k) : Λ.To (fun n j => (X n j).scalarMap₂ f ⊔ (W n j).bot) (Y.scalarMap₂ f) := Λ.kmap f h
protected theorem limit_scalarComap_inf_top (f : Matrix ι κ k) : Λ.To (fun n j => (X n j).scalarComap f ⊓ (W n j).top) (Y.scalarComap f) := Λ.kcomap f h
protected theorem map (f : Mat ι κ) : Λ.To (fun n j => (X n j).map f ⊔ (W n j).bot) (Y.map f) := by simpa using h.limit_scalarMap_sup_bot (f.toK k)
protected theorem comap (f : Mat κ ι) : Λ.To (fun n j => (X n j).comap f ⊓ (W n j).top) (Y.comap f) := by simpa using h.limit_scalarComap_inf_top (f.toK k)

include h'

protected theorem inf : Λ.To (fun n j => X n j ⊓ X' n j) (Y ⊓ Y') := Λ.inf h h'

theorem tendsto_excess₂ : Tendsto (fun n => (W n).exc (X n) (X' n)) 𝒰 (𝓝 (exc Y Y')) := by
  simpa only [Stage.stage_excess_eq_rk_sub, excess_eq_rank_sub_rank_inf₂] using h.tendsto_rk.sub (h.inf h').tendsto_rk

theorem tendsto_dist : Tendsto (fun n => (W n).dist (X n) (X' n)) 𝒰 (𝓝 (dist Y Y')) := by
  simpa only [Stage.dist_eq, dist_eq_excess_add_excess] using (h.tendsto_excess₂ h').add (h'.tendsto_excess₂ h)

theorem le_iff : Y ≤ Y' ↔ Tendsto (fun n => (W n).exc (X n) (X' n)) 𝒰 (𝓝 0) :=
  excess_eq_zero₂.symm.trans ⟨fun e => e ▸ h.tendsto_excess₂ h', tendsto_nhds_unique (h.tendsto_excess₂ h')⟩

theorem eq_iff : Y = Y' ↔ Tendsto (fun n => (W n).dist (X n) (X' n)) 𝒰 (𝓝 0) :=
  dist_eq_zero.symm.trans ⟨fun e => e ▸ h.tendsto_dist h', tendsto_nhds_unique (h.tendsto_dist h')⟩

theorem mono (l : ∀ᶠ n in 𝒰, X n ≤ X' n) : Y ≤ Y' := (h.le_iff h').2 (tendsto_const_nhds.congr' (l.mono fun n l => ((W n).stage_excess_of_le l).symm))
theorem le (l : X ≤ X') : Y ≤ Y' := h.mono h' (.of_forall l)

protected theorem sup : Λ.To (fun n j => X n j ⊔ X' n j) (Y ⊔ Y') := by
  obtain ⟨S, s⟩ := Λ.exists_lim (h.has.sup h'.has)
  have := tendsto_nhds_unique (s.tendsto_rk.add (h.inf h').tendsto_rk) (by simpa only [Stage.rk_sup_add_inf] using h.tendsto_rk.add h'.tendsto_rk)
  rwa [eq_of_le_of_rk_le (sup_le (h.le s fun _ _ => le_sup_left) (h'.le s fun _ _ => le_sup_right)) (by linarith [rk_sup_add_inf Y Y'])]

end To

theorem To.unique (h : Λ.To X Y) (h' : Λ.To X Y') : Y = Y' := (h.le h' le_rfl).antisymm (h'.le h le_rfl)
theorem To.dist_zero (h : Λ.To X Y) (h' : Λ.To X' Y) : Tendsto (fun n => (W n).dist (X n) (X' n)) 𝒰 (𝓝 0) := (h.eq_iff h').1 rfl

theorem To.congr (h : Λ.To X Y) (x : W.Has X') (d : Tendsto (fun n => (W n).dist (X' n) (X n)) 𝒰 (𝓝 0)) : Λ.To X' Y :=
  let ⟨_, t⟩ := Λ.exists_lim x; (t.eq_iff h).2 d ▸ t

variable (Λ)

theorem to_top : Λ.To W.top (⊤ : K.Sub ι) := (Λ.exists_to (⊤ : K.Sub ι)).elim fun _ h => by simpa using h.limit_scalarComap_inf_top (0 : Matrix ι ι k)
theorem to_bot : Λ.To W.bot (⊥ : K.Sub ι) := (Λ.exists_to (⊤ : K.Sub ι)).elim fun _ h => by simpa using h.limit_scalarMap_sup_bot (0 : Matrix ι ι k)
theorem to_hi : Λ.To (fun n j => (W n j).hi) ⊤ := Λ.to_top.of_eq (by simp)
theorem to_lo : Λ.To (fun n j => (W n j).lo) ⊥ := Λ.to_bot.of_eq (by simp)

include Λ in
theorem tendsto_size : Tendsto (fun n => (W n).size) 𝒰 (𝓝 1) := by
  simpa using (Λ.to_top (ι := Unit)).tendsto_rk.congr fun n => (W n).rk_top

def lim (X : W.Family ι) : K.Sub ι := Classical.epsilon (Λ.To X)

theorem to_lim (h : W.Has X) : Λ.To X (Λ.lim X) := Classical.epsilon_spec (Λ.exists_lim h)

variable {Λ}

namespace To

theorem lim_eq (h : Λ.To X Y) : Λ.lim X = Y := (Λ.to_lim h.has).unique h

theorem inf_kcomap {X' : W.Family κ} {Y'} (h : Λ.To X Y) (h' : Λ.To X' Y') (f : Matrix κ ι k) :
    Λ.To (fun n j => X n j ⊓ (X' n j).scalarComap f) (Y ⊓ Y'.scalarComap f) :=
  (h.inf (h'.limit_scalarComap_inf_top f)).of_eq fun n j => by have := (h.has.has n j).le_top; order

theorem limit_scalarMap_sup {X' : W.Family κ} {Y'} (h : Λ.To X Y) (h' : Λ.To X' Y') (f : Matrix κ ι k) :
    Λ.To (fun n j => (X n j).scalarMap₂ f ⊔ X' n j) (Y.scalarMap₂ f ⊔ Y') :=
  ((h.limit_scalarMap_sup_bot f).sup h').of_eq fun n j => by have := (h'.has.has n j).bot_le; order

protected theorem finsetInf {β : Type*} {s : Finset β} {X : β → W.Family ι} {Y : β → K.Sub ι} (h : ∀ a ∈ s, Λ.To (X a) (Y a)) :
    Λ.To (fun n j => s.inf (X · n j) ⊓ (W n j).top) (s.inf Y) := by
  induction s using Finset.cons_induction with
  | empty => simpa using Λ.to_top
  | cons a s _ i => simpa [inf_assoc] using (h a (by simp)).inf (i fun b m => h b (by simp [m]))

protected theorem finsetSup {β : Type*} {s : Finset β} {X : β → W.Family ι} {Y : β → K.Sub ι} (h : ∀ a ∈ s, Λ.To (X a) (Y a)) :
    Λ.To (fun n j => s.sup (X · n j) ⊔ (W n j).bot) (s.sup Y) := by
  induction s using Finset.cons_induction with
  | empty => simpa using Λ.to_bot
  | cons a s _ i => simpa [sup_assoc] using (h a (by simp)).sup (i fun b m => h b (by simp [m]))

theorem inter_comap {X : α → W.Family ι} {Y : α → K.Sub ι} (h : ∀ a, Λ.To (X a) (Y a)) (f : α → Mat κ ι) :
    Λ.To (fun n j => inter (fun a => (X a n j).comap (f a)) ⊓ (W n j).top) (inter fun a => (Y a).comap (f a)) :=
  (To.finsetInf fun a _ => (h a).comap (f a)).of_eq fun n j => by ext; simp +contextual [-mem_pow]

protected theorem pi {X : α → W.Family ι} {Y : α → K.Sub ι} (h : ∀ a, Λ.To (X a) (Y a)) : Λ.To (fun n j => .pi (X · n j)) (.pi Y) :=
  (inter_comap h _).of_eq fun n j => inf_eq_left.2 (Piece.Has.pi fun a => (h a).has.has n j).le_top

protected theorem right (h : Λ.To X Y) : Λ.To (fun n j => (X n j).right κ) (Y.right κ) := .pi fun _ => h

protected theorem pow {X : W.Family Unit} {Y} (h : Λ.To X Y) : Λ.To (fun n j => (X n j).pow ι) (Y.pow ι) :=
  (inter_comap (fun _ => h) _).of_eq fun n j => inf_eq_left.2 (h.has.has n j).pow.le_top

protected theorem reindex (h : Λ.To X Y) (e : ι ≃ κ) : Λ.To (fun n j => (X n j).reindex e) (Y.reindex e) :=
  (h.comap _).of_eq fun n j => inf_eq_left.2 ((h.has.has n j).reindex e).le_top

protected theorem left (h : Λ.To X Y) : Λ.To (fun n j => (X n j).left κ) (Y.left κ) := by simpa only [left_eq_right] using h.right.reindex _

protected theorem prod {X' : W.Family κ} {Y'} (h : Λ.To X Y) (h' : Λ.To X' Y') : Λ.To (fun n j => (X n j).prod (X' n j)) (Y.prod Y') :=
  ((h.comap .fst).inf (h'.comap .snd)).of_eq fun n j => by
    rw [← inf_inf_distrib_right]; exact inf_eq_left.2 ((h.has.prod h'.has).has n j).le_top

end To

variable (Λ) (Λ' : W'.Limit 𝒰' k K')

include Λ in
theorem complete [Unbounded (𝒰 : Filter I)] : Complete K := by
  refine ⟨Metric.complete_of_convergent_controlled_sequences (fun n => 1 / (n + 1)) (fun _ => by positivity) fun Y h => ?_⟩
  choose X m using fun n => Λ.exists_to (Y n)
  obtain ⟨a, t, ha⟩ := exists_slow (l := 𝒰) (p := fun a i => ∀ n ≤ a, (W i).dist (X a i) (X n i) ≤ 1 / (n + 1)) fun a =>
    (Set.finite_Iic a).eventually_all.2 fun n l => ((m a).tendsto_dist (m n)).eventually_le_const (h n a n l le_rfl)
  obtain ⟨S, s⟩ := Λ.exists_lim (Has.splice (fun n => (m n).has) a)
  refine ⟨S, tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat⟩
  rw [dist_comm]; refine le_of_tendsto (s.tendsto_dist (m n)) ?_
  filter_upwards [ha, t.eventually_ge_atTop n] with i h l using h _ le_rfl n l

variable (φ : ∀ {ι : Type} [Finite ι], W.Family ι → W'.Family ι) (has : ∀ {ι : Type} [Finite ι] {X : W.Family ι}, W.Has X → W'.Has (φ X))
  (le : ∀ {ι κ : Type} [Finite ι] [Finite κ] {X : W.Family ι} {Y : W.Family κ} (f : Matrix κ ι k), W.Has X → W.Has Y →
    (∀ n j, X n j ≤ (Y n j).scalarComap f) → ∀ n j, φ X n j ≤ (φ Y n j).scalarComap f)
  (rank : ∀ {ι : Type} [Finite ι] {X : W.Family ι} {r}, W.Has X → Tendsto (fun n => (W n).rk (X n)) 𝒰 (𝓝 r) → Tendsto (fun n => (W' n).rk (φ X n)) 𝒰' (𝓝 r))
include has le rank

theorem exists_spec : ∃ ψ : Spec K K', ψ.KeepsScalars k ∧ ∀ {ι : Type} [Finite ι] {X : W.Family ι} {Y}, Λ.To X Y → Λ'.To (φ X) (ψ Y) := by
  have t {ι : Type} [Finite ι] {X : W.Family ι} {Y} (h : Λ.To X Y) := Λ'.to_lim (has h.has)
  have r {ι : Type} [Finite ι] {X : W.Family ι} {Y} (h : Λ.To X Y) := tendsto_nhds_unique (t h).tendsto_rk (rank h.has h.tendsto_rk)
  have key {ι κ : Type} [Finite ι] [Finite κ] {X : W.Family ι} {X' : W.Family κ} {Y Y'} {f : Matrix κ ι k} (h : Λ.To X Y) (h' : Λ.To X' Y')
      (l : Y ≤ Y'.scalarComap f) : Λ'.lim (φ X) ≤ (Λ'.lim (φ X')).scalarComap f := by
    classical
    have i := h.inf_kcomap h' f
    rw [inf_eq_left.2 l] at i
    rw [← eq_of_le_of_rk_le ((t i).le (t h) fun n j => by simpa using le 1 i.has h.has (by simp) n j) (by rw [r i, r h])]
    exact (t i).le ((t h').limit_scalarComap_inf_top f) fun n j => le_inf (le f i.has h'.has (by simp) n j) ((t i).has.has n j).le_top
  have s {ι : Type} [Finite ι] (Y : K.Sub ι) := (Λ.exists_to Y).choose_spec
  refine ⟨⟨⟨fun Y => Λ'.lim (φ (Λ.exists_to Y).choose), eq_of_le_of_rk_le le_top (by simp [r (s _)]), rk_eq_zero.1 (by rw [r (s _), rk_bot]),
    fun {_ _ _ _ f Y Y'} l => by simpa using key (f := f.toK k) (s Y) (s Y') (by simpa)⟩, fun Y => r (s Y)⟩, ⟨key (s _) (s _)⟩, fun {ι _ X Y} h => ?_⟩
  classical
  convert t h using 1
  exact le_antisymm (by simpa using key (f := 1) (s Y) h (by simp)) (by simpa using key (f := 1) h (s Y) (by simp))

theorem exists_emb (ge : ∀ {ι κ : Type} [Finite ι] [Finite κ] {X : W.Family ι} {Y : W.Family κ} (f : Matrix κ ι k), W.Has X → W.Has Y →
      ∀ n j, φ X n j ⊓ (φ Y n j).scalarComap f ≤ φ (fun n j => X n j ⊓ (Y n j).scalarComap f) n j) :
    ∃ ψ : Emb K K', ψ.KeepsScalars k ∧ ∀ {ι : Type} [Finite ι] {X : W.Family ι} {Y}, Λ.To X Y → Λ'.To (φ X) (ψ Y) := by
  obtain ⟨ψ, s, t⟩ := Λ.exists_spec Λ' @φ @has @le @rank
  refine ⟨ψ.embOf fun f Y Y' => ?_, s, t⟩
  obtain ⟨X, h⟩ := Λ.exists_to Y; obtain ⟨X', h'⟩ := Λ.exists_to Y'
  simpa using ((t h).inf_kcomap (t h') (f.toK k)).le (t (h.inf_kcomap h' (f.toK k))) (ge _ h.has h'.has)

end Points.Construction.Flat.Stages.Limit
end GaussianFoundations
