import Gln.Reciprocity.FontaineMazur.LinearSystem.Basic

noncomputable section

open MetricLattice ValuedModule Matrix

namespace FontaineMazurTheory.System

variable {Λ : DepthSpace} (M : System Λ)

def finiteSub : Sublattice (M.Sub Unit) := ⟨{S | M.FinDeg S}, fun _ h _ => FinDeg.sup h, fun _ h _ => FinDeg.inf h⟩

instance : BoundedOrder M.finiteSub := Subtype.boundedOrder (p := (· ∈ M.finiteSub)) FinDeg.bot FinDeg.top

instance : MetricLattice M.finiteSub where
  val S := val S.1
  val_sup_add_val_inf S T := val_sup_add_val_inf S.1 T.1
  dist_eq S T := MetricLattice.dist_eq S.1 T.1
  val_strictMono _ _ h := val_strictMono (Subtype.coe_lt_coe.2 h)

@[simp] theorem finiteSub_bot : (⊥ : M.finiteSub).1 = ⊥ := rfl

@[simp] theorem finiteSub_top : (⊤ : M.finiteSub).1 = ⊤ := rfl

theorem val_finiteSub (S : M.finiteSub) : val S = val S.1 := rfl

def moveSub (m : Move) : BoundedLatticeHom M.finiteSub M.finiteSub where
  toFun S := ⟨(M.act m).app S.1, FinDeg.act S.2 m⟩
  map_sup' _ _ := Subtype.ext (Hom.app_sup ..)
  map_inf' _ _ := Subtype.ext (Hom.app_inf ..)
  map_top' := Subtype.ext (Reduction.app_top _)
  map_bot' := Subtype.ext (Reduction.app_bot _)

@[simp] theorem coe_moveSub (m S) : (M.moveSub m S).1 = (M.act m).app S.1 := rfl

@[simp] theorem val_moveSub (m S) : val (M.moveSub m S) = val S := val_hom_app S.1 _

structure Presentation where
  {ι : Type}
  [fintype : Fintype ι]
  twist : ι → Λ
  source : M.Sub ι
  row : Matrix Unit ι ℚ
  finDeg : M.FinDeg source

namespace Presentation

attribute [instance] fintype
attribute [local simp] onTuples_mul onTuples_fromRows onTuples_fromCols onTuples_neg

variable {M} (P Q : M.Presentation) (T : M.finiteSub)

def span : M.finiteSub := ⟨P.source.map P.row, P.finDeg.map _⟩

abbrev ker : M.Sub P.ι := P.source.infKer P.row

def deg : ℝ := M.deg P.twist P.source - M.deg P.twist P.ker

theorem mem_span {y} : y ∈ P.span.1 ↔ ∃ x ∈ P.source, P.row.onTuples _ x = y := Sub.mem_map

def Maps : Prop := ∃ t, RespectsTwists t P.twist Q.twist ∧
  ∀ x ∈ P.source, t.onTuples _ x ∈ Q.source ∧ Q.row.onTuples _ (t.onTuples _ x) = P.row.onTuples _ x

abbrev sum : M.Presentation :=
  ⟨Sum.elim P.twist Q.twist, P.source.directSum Q.source, P.row.fromCols Q.row, P.finDeg.directSum Q.finDeg⟩

abbrev meet : M.Presentation :=
  ⟨Sum.elim P.twist Q.twist, (P.sum Q).ker, P.row.fromCols 0, (P.sum Q).finDeg.infKer _⟩

abbrev restrict : M.Presentation := ⟨P.twist, P.source.infComap P.row T, P.row, P.finDeg.infComap _ T.2⟩

abbrev shift (δ : Λ) : M.Presentation := ⟨(P.twist · + δ), P.source, P.row, P.finDeg⟩

abbrev act (m : Move) : M.Presentation := ⟨P.twist, (M.act m).app P.source, P.row, P.finDeg.act m⟩

variable (M) in
abbrev unit : M.Presentation := ⟨0, (⊤ : M.Sub Unit), 1, .top⟩

section

variable {P Q} {R : M.Presentation}

theorem respects_select {ι κ : Type} {δ : ι → Λ} {γ : κ → Λ} {e : κ → ι} (h : ∀ j, δ (e j) ≤ γ j) :
    RespectsTwists (selectionMatrix ℚ e) δ γ := fun j i ne => by
  obtain rfl : e j = i := by by_contra h; simp [selectionMatrix, h, Ne.symm h] at ne
  exact h j

theorem Maps.of_comp (e : Q.ι → P.ι) (le : ∀ j, P.twist (e j) ≤ Q.twist j)
    (h : ∀ x ∈ P.source, x ∘ e ∈ Q.source ∧ Q.row.onTuples _ (x ∘ e) = P.row.onTuples _ x) : P.Maps Q :=
  ⟨_, respects_select le, by simpa only [onTuples_selectionMatrix] using h⟩

theorem Maps.of_equiv (e : Q.ι ≃ P.ι) (twist : ∀ j, P.twist (e j) = Q.twist j)
    (row : ∀ j, P.row () (e j) = Q.row () j) (mem : ∀ x ∈ P.source, x ∘ e ∈ Q.source) : P.Maps Q :=
  .of_comp e (twist · |>.le) fun x hx => ⟨mem x hx, funext fun ⟨⟩ => by
    simpa [onTuples_apply, row] using e.sum_comp fun i => P.row () i • x i⟩

theorem Maps.rfl : P.Maps P := .of_comp id (fun _ => le_rfl) fun _ h => ⟨h, _root_.rfl⟩

theorem Maps.trans : P.Maps Q → Q.Maps R → P.Maps R := by
  rintro ⟨t, ht, h⟩ ⟨s, hs, h'⟩
  refine ⟨s * t, fun k i ne => ?_, fun x hx => by simpa [(h x hx).2] using h' _ (h x hx).1⟩
  obtain ⟨j, -, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  exact (ht j i (right_ne_zero_of_mul ne)).trans (hs k j (left_ne_zero_of_mul ne))

theorem Maps.span_le : P.Maps Q → P.span ≤ Q.span := fun ⟨_, _, h⟩ =>
  Sub.map_le_iff_forall_onTuples_mem.2 fun x hx => Sub.mem_map.2 ⟨_, h x hx⟩

theorem Maps.deg_le (maps : P.Maps Q) (eq : P.span = Q.span) : P.deg ≤ Q.deg := by
  obtain ⟨t, ht, h⟩ := maps
  have := M.deg_add_le ht P.finDeg (Q.finDeg.infKer Q.row)
  have ker : P.source.infComap t Q.ker = P.ker := by ext x; simp +contextual [h]
  have onto : P.source.mapSup t Q.ker = Q.source := by
    refine le_antisymm (Sub.mapSup_le_iff.2 ⟨Sub.mem_hom.2 fun x hx => (h x hx).1, Sub.infComap_le_left _ _ _⟩)
      (Sub.le_def.2 fun y hy => ?_)
    obtain ⟨x, hx, e⟩ := P.mem_span.1 (eq ▸ Q.mem_span.2 ⟨y, hy, _root_.rfl⟩)
    exact Sub.mem_mapSup.2 ⟨x, hx, y - t.onTuples _ x,
      Sub.mem_infKer.2 ⟨sub_mem hy (h x hx).1, by simp [h x hx, e]⟩, by simp⟩
  rw [ker, onto] at this
  unfold deg; linarith

open Classical in
theorem Maps.inl : P.Maps (P.sum Q) :=
  ⟨fromRows 1 0, by rintro (j | j) i <;> simp +contextual [one_apply], by simp⟩

open Classical in
theorem Maps.inr : Q.Maps (P.sum Q) :=
  ⟨fromRows 0 1, by rintro (j | j) i <;> simp +contextual [one_apply], by simp⟩

theorem Maps.sum : P.Maps R → Q.Maps R → (P.sum Q).Maps R := by
  rintro ⟨t, ht, h⟩ ⟨s, hs, h'⟩
  refine ⟨t.fromCols s, fun j => Sum.rec (ht j) (hs j), fun x hx => ?_⟩
  obtain ⟨l, r⟩ := Sub.mem_directSum.1 hx
  simp [add_mem, h _ l, h' _ r]

theorem Maps.fst : (P.meet Q).Maps P := .of_comp .inl (fun _ => le_rfl) (by simp +contextual)

open Classical in
theorem Maps.snd : (P.meet Q).Maps Q :=
  ⟨fromCols 0 (-1), by rintro j (i | i) <;> simp +contextual [one_apply],
    by simp +contextual [add_eq_zero_iff_eq_neg]⟩

theorem Maps.meet : R.Maps P → R.Maps Q → R.Maps (P.meet Q) := by
  rintro ⟨t, ht, h⟩ ⟨s, hs, h'⟩
  exact ⟨t.fromRows (-s), Sum.rec ht fun j i ne => hs j i (neg_ne_zero.1 ne),
    fun x hx => by simp [h x hx, h' x hx]⟩

theorem maps_restrict : (P.restrict T).Maps P := .of_comp id (fun _ => le_rfl) (by simp +contextual)

variable {T} in
theorem Maps.restrict : Q.Maps P → Q.span ≤ T → Q.Maps (P.restrict T) := fun ⟨t, ht, h⟩ le =>
  ⟨t, ht, fun x hx => by simpa [h x hx] using Sub.map_le_iff_forall_onTuples_mem.1 le x hx⟩

theorem Maps.shift {δ δ' : Λ} (le : δ ≤ δ') : P.Maps Q → (P.shift δ).Maps (Q.shift δ') :=
  fun ⟨t, ht, h⟩ => ⟨t, fun j i ne => add_le_add (ht j i ne) le, h⟩

theorem maps_iff : P.Maps Q ↔ ∃ t, RespectsTwists t P.twist Q.twist ∧
    t ∈ P.source.hom Q.source ∧ Q.row * t - P.row ∈ P.source.hom ⊥ := by
  have (s t : Matrix Unit P.ι ℚ) (x : _ → M.Carrier) : (s - t).onTuples _ x = s.onTuples _ x - t.onTuples _ x := by
    ext; simp [onTuples_apply, sub_smul]
  simp [Maps, Sub.mem_hom, this, sub_eq_zero, forall_and]

theorem Maps.act (m : Move) (h : P.Maps Q) : (P.act m).Maps (Q.act m) := by
  obtain ⟨t, ht, h, h'⟩ := maps_iff.1 h
  exact maps_iff.2 ⟨t, ht, (M.act m).isLax.mem_hom t h,
    (M.act m).app_bot (ι := Unit) ▸ (M.act m).isLax.mem_hom (Q.row * t - P.row) h'⟩

end

@[simp] theorem span_sum : (P.sum Q).span = P.span ⊔ Q.span := Subtype.ext <| by
  simpa [span] using Sub.map_directSum_mul_fromCols P.source P.row 1 Q.source Q.row

@[simp] theorem span_meet : (P.meet Q).span = P.span ⊓ Q.span := Subtype.ext <| by
  simpa [span] using Sub.map_infKer_directSum P.source P.row 1 Q.source Q.row

theorem deg_modular : (P.sum Q).deg + (P.meet Q).deg = P.deg + Q.deg := by
  have : (P.meet Q).ker = P.ker.directSum Q.ker := by ext x; simp; grind
  simp only [deg, this, deg_directSum _ P.finDeg Q.finDeg,
    deg_directSum _ (P.finDeg.infKer P.row) (Q.finDeg.infKer Q.row), Sum.elim_comp_inl, Sum.elim_comp_inr]
  ring

@[simp] theorem span_restrict : (P.restrict T).span = T ⊓ P.span := Subtype.ext <| by
  ext y; simp [mem_span]; grind

theorem ker_restrict : (P.restrict T).ker = P.ker := by ext x; simp +contextual

theorem deg_restrict : (P.restrict T).deg = M.deg P.twist (P.source.infComap P.row T) - M.deg P.twist P.ker := by
  rw [deg, ker_restrict]

theorem val_source : val P.source = val P.span + val P.ker := (RankModule.dim_map_add_dim_infKer ..).symm

variable {P T} in
theorem val_preimage (le : T ≤ P.span) : val (P.source.infComap P.row T) = val T + val P.ker := by
  simpa only [span_restrict, ker_restrict, inf_eq_left.2 le] using (P.restrict T).val_source

theorem deg_shift (δ : Λ) : (P.shift δ).deg = P.deg + size δ * val P.span := by
  simp only [deg, M.deg_add_const _ δ P.finDeg, M.deg_add_const _ δ (P.finDeg.infKer P.row), val_source]
  ring

theorem span_act (m) : (P.act m).span = M.moveSub m P.span := Subtype.ext (Hom.app_map ..).symm

theorem deg_act (m) : (P.act m).deg = P.deg := by
  simp only [deg, ker, ← Hom.app_infKer, M.deg_act m _ P.finDeg, M.deg_act m _ (P.finDeg.infKer P.row)]

theorem act_laws : Move.Laws fun m (P : M.Presentation) => P.act m := by
  have h {ι} [Fintype ι] := M.laws ι
  constructor <;> intros <;>
    simp only [act, h.rename_refl, h.rename_rename, h.perm_one, h.perm_perm, h.rename_perm, h.perm_odd]

structure Isometric : Prop where
  maps : P.Maps Q
  span : P.span = Q.span
  deg : P.deg = Q.deg

variable {P Q} {P' Q' R : M.Presentation}

theorem Isometric.trans (h : P.Isometric Q) (h' : Q.Isometric R) : P.Isometric R :=
  ⟨h.maps.trans h'.maps, h.span.trans h'.span, h.deg.trans h'.deg⟩

theorem Maps.isometric (h : P.Maps Q) (h' : Q.Maps P) : P.Isometric Q :=
  have eq := h.span_le.antisymm h'.span_le
  ⟨h, eq, (h.deg_le eq).antisymm (h'.deg_le eq.symm)⟩

theorem Isometric.sum_meet (h : P'.Isometric P) (h' : Q'.Isometric Q) :
    (P'.sum Q').Isometric (P.sum Q) ∧ (P'.meet Q').Isometric (P.meet Q) := by
  have s : (P'.sum Q').Maps (P.sum Q) := .sum (h.maps.trans .inl) (h'.maps.trans .inr)
  have m : (P'.meet Q').Maps (P.meet Q) := .meet (.trans .fst h.maps) (.trans .snd h'.maps)
  have es : (P'.sum Q').span = (P.sum Q).span := by simp only [span_sum, h.span, h'.span]
  have em : (P'.meet Q').span = (P.meet Q).span := by simp only [span_meet, h.span, h'.span]
  refine ⟨⟨s, es, ?_⟩, m, em, ?_⟩ <;>
    linarith [s.deg_le es, m.deg_le em, P.deg_modular Q, P'.deg_modular Q', h.deg, h'.deg]

theorem Isometric.pullback (h : Q'.Isometric Q) (maps : P.Maps Q) : (P.meet Q').Isometric P :=
  ((Maps.rfl.isometric .rfl).sum_meet h).2.trans (Maps.fst.isometric (.meet .rfl maps))

instance : Preorder M.Presentation where
  le P Q := ∃ P', Isometric P' P ∧ P'.Maps Q
  le_refl P := ⟨P, Maps.rfl.isometric .rfl, .rfl⟩
  le_trans _ _ _ := fun ⟨_, i, m⟩ ⟨_, j, n⟩ => ⟨_, (j.pullback m).trans i, .trans .snd n⟩

theorem Maps.le (h : P.Maps Q) : P ≤ Q := ⟨P, Maps.rfl.isometric .rfl, h⟩

theorem Isometric.ge (h : P.Isometric Q) : Q ≤ P := ⟨P, h, .rfl⟩

theorem span_mono : P ≤ Q → P.span ≤ Q.span := fun ⟨_, i, m⟩ => i.span ▸ m.span_le

theorem deg_mono : P ≤ Q → P.span = Q.span → P.deg ≤ Q.deg := fun ⟨_, i, m⟩ eq => i.deg ▸ m.deg_le (i.span.trans eq)

theorem ge_of_deg_eq : P ≤ Q → P.span = Q.span → P.deg = Q.deg → Q ≤ P := fun ⟨P', i, m⟩ s d =>
  ⟨P', ⟨m, i.span.trans s, i.deg.trans d⟩, i.maps⟩

theorem sum_le : P ≤ R → Q ≤ R → P.sum Q ≤ R := fun ⟨_, i, m⟩ ⟨_, j, n⟩ => ⟨_, (i.sum_meet j).1, m.sum n⟩

theorem le_meet : R ≤ P → R ≤ Q → R ≤ P.meet Q := fun ⟨_, i, m⟩ ⟨_, j, n⟩ =>
  ⟨_, (j.pullback i.maps).trans i, .meet (.trans .fst m) (.trans .snd n)⟩

variable {T} in
theorem le_restrict_iff : Q ≤ P.restrict T ↔ Q ≤ P ∧ Q.span ≤ T :=
  ⟨fun h => ⟨h.trans (maps_restrict T).le, (span_mono h).trans (by simp)⟩,
    fun ⟨⟨_, i, m⟩, le⟩ => ⟨_, i, m.restrict (i.span ▸ le)⟩⟩

theorem monotone_of_maps {F : M.Presentation → M.Presentation} (maps : ∀ {P Q}, P.Maps Q → (F P).Maps (F Q))
    (eq : ∀ {P Q}, P.span = Q.span → P.deg = Q.deg → (F P).span = (F Q).span ∧ (F P).deg = (F Q).deg) :
    Monotone F := fun _ _ ⟨_, i, m⟩ => ⟨_, ⟨maps i.maps, (eq i.span i.deg).1, (eq i.span i.deg).2⟩, maps m⟩

end Presentation

end FontaineMazurTheory.System
