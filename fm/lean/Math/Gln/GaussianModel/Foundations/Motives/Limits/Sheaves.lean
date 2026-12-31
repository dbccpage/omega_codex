import Gln.GaussianModel.Foundations.Motives.Limits.Defs
import Gln.GaussianModel.Foundations.Sheaves.MonoidAction

noncomputable section
namespace GaussianFoundations.Motives.SubspaceLimitRule
open Filter Topology Lin.Sub Sheaf
variable {𝒰 : Ultrafilter ℕ} {L L' : Lin} [World L] [World L'] [Sheaves L] [Sheaves L'] {Λ : SubspaceLimitRule 𝒰 L L'} {ι κ α β : Type}
  [Finite ι] [Finite κ] [Finite α] [Finite β]

def pres (f : Mat κ ι) (V : κ → L.Div) (X : L.Sub κ) : L.Sheaf ι := (sheaf X ⊓ ideals V).map f

@[simp] theorem ideals_zero : ideals (0 : ι → L.Div) = ⊤ := by ext; simp

theorem pres_fibre (g : Mat ι κ) (f : Mat α ι) (f' : Mat β κ) (V V') {X : L.Sub α} {Y} (b : Bdl X) (b' : Bdl Y) : pres f V X ⊓ (pres f' V' Y).comap g =
    pres (f.comp .fst) (Sum.elim V V') (X.prod Y ⊓ ker (f'.comp .snd - (g.comp f).comp .fst)) := by
  unfold pres
  rw [sheaf_inf (by in_class) (by in_class), sheaf_prod b b', sheaf_ker, ideals_elim]
  ext x; simp only [Lin.Sub.mem_map, Lin.Sub.mem_inf, mem_prod, Lin.Sub.mem_comap, Lin.Sub.mem_bot, Mat.sub_app, Mat.comp_app, Mat.pull_app, sub_eq_zero]
  exact ⟨fun ⟨⟨y, h, e⟩, z, h', e'⟩ => ⟨Sum.elim y z, ⟨⟨⟨h.1, h'.1⟩, e'.trans (e ▸ rfl)⟩, h.2, h'.2⟩, e⟩,
    fun ⟨z, h, e⟩ => ⟨⟨_, ⟨h.1.1.1, h.2.1⟩, e⟩, _, ⟨h.1.1.2, h.2.2⟩, e ▸ h.1.2⟩⟩

theorem ideal_smul_pres (f : Mat κ ι) {V : κ → L.Div} {U : L.Div} (p : 0 ≤ U) (q : ∀ k, 0 ≤ V k) (X) :
    ideal U • pres f V X = pres f (fun k => U + V k) X := by
  rw [pres, smul_map _ (by simp), inf_comm, smul_inf_sheaf (by simp) (by simp), ideal_smul_ideals p q, inf_comm, pres]

theorem len_pres (f : Mat κ ι) {V : κ → L.Div} {U : ι → L.Div} (p : ∀ i, 0 ≤ U i) (q : ∀ k, 0 ≤ V k) {X} (b : Bdl X) :
    len (pres f V X) (ideals U) = vol (fun i => -Sum.elim V 0 i) (X.comap .fst ⊓ ker (f.comp .fst - .snd)) -
      vol (fun i => -Sum.elim V U i) (X.comap .fst ⊓ ker (f.comp .fst - .snd)) := by
  have k {U : ι → L.Div} (p : ∀ i, 0 ≤ U i) :
      height (sheaf X ⊓ ideals V ⊓ (ideals U).comap f) = -deg (fun i => -Sum.elim V U i) (X.comap .fst ⊓ ker (f.comp .fst - .snd)) := by
    rw [← height_inf_ideals (Sum.rec q p) (by in_class), ← height_map_eq (f := .pair (1 : Mat κ κ) f) fun x _ e => by simp_all [funext_iff],
      sheaf_inf (by in_class) (by in_class), sheaf_comap _ b, sheaf_ker, ideals_elim]
    congr 1; refine le_antisymm (map_le_iff.2 fun x h => by simp_all [-mem_ideals]) fun x h => ⟨fun k => x (.inl k), ?_⟩
    simp_all [-mem_ideals, sub_eq_zero]; exact funext (by simp)
  have := k (U := 0) fun _ => le_rfl
  simp only [ideals_zero, Lin.Sub.comap_top, inf_top_eq] at this
  rw [pres, len_map, len_eq, k p, this, deg, deg]; ring

def Matched (Λ : SubspaceLimitRule 𝒰 L L') (F : ℕ → L.Sheaf ι) (F' : ℕ → L'.Sheaf ι) : Prop :=
  ∃ (κ : Type) (_ : Finite κ) (f : Mat κ ι) (V : κ → L.Div) (V' : κ → L'.Div) (X : ℕ → L.Sub κ) (X' : ℕ → L'.Sub κ) (Y : L'.Sub κ),
    (∀ k, 0 ≤ V k ∧ 0 ≤ V' k ∧ (V k, V' k) ∈ Λ.divs) ∧ Λ.To X Y ∧ Tendsto X' 𝒰 (𝓝 Y) ∧
      ∀ n, Bdl (X n) ∧ Bdl (X' n) ∧ F n = pres f V (X n) ∧ F' n = pres f V' (X' n)

theorem exists_bdl_tendsto_dist (X : ℕ → L.Sub ι) : ∃ B : ℕ → L.Sub ι, (∀ n, Bdl (B n)) ∧ Tendsto (fun n => dist (X n) (B n)) atTop (𝓝 0) := by
  choose B b d using fun n : ℕ => Degrees.dense.exists_dist_lt (X n) (Nat.one_div_pos_of_nat (n := n))
  exact ⟨B, b, squeeze_zero (fun _ => dist_nonneg) (fun n => (d n).le) tendsto_one_div_add_atTop_nhds_zero_nat⟩

theorem matched_sheaf {X : ℕ → L.Sub ι} {X' Y} (t : Λ.To X Y) (t' : Tendsto X' 𝒰.1 (𝓝 Y)) (b : ∀ n, Bdl (X n)) (b' : ∀ n, Bdl (X' n)) :
    Λ.Matched (fun n => sheaf (X n)) fun n => sheaf (X' n) :=
  ⟨ι, ‹_›, 1, 0, 0, X, X', Y, fun _ => ⟨le_rfl, le_rfl, zero_mem Λ.divs⟩, t, t', by simp [pres, b, b']⟩

theorem matched_ideals {V : ι → L.Div} {V'} (d : ∀ k, 0 ≤ V k ∧ 0 ≤ V' k ∧ (V k, V' k) ∈ Λ.divs) : Λ.Matched (fun _ => ideals V) fun _ => ideals V' :=
  ⟨ι, ‹_›, 1, V, V', _, _, _, d, Λ.to_top, tendsto_const_nhds, by simp [pres]⟩

theorem matched_ideal {V V'} (p : 0 ≤ V) (p' : 0 ≤ V') (d : (V, V') ∈ Λ.divs) : Λ.Matched (fun _ => ideal V) fun _ => ideal V' := by
  simpa using matched_ideals (ι := Unit) fun _ => ⟨p, p', d⟩

theorem matched_top : Λ.Matched (ι := ι) (fun _ => ⊤) fun _ => ⊤ := by
  simpa using matched_sheaf (ι := ι) Λ.to_top tendsto_const_nhds (by simp) (by simp)

theorem matched_bot : Λ.Matched (ι := ι) (fun _ => ⊥) fun _ => ⊥ := by
  simpa using matched_sheaf (ι := ι) Λ.to_bot tendsto_const_nhds (by simp) (by simp)

namespace Matched
variable {F H : ℕ → L.Sheaf ι} {F' H' : ℕ → L'.Sheaf ι} {G : ℕ → L.Sheaf κ} {G' : ℕ → L'.Sheaf κ}

theorem fibre (h : Λ.Matched F F') (k : Λ.Matched G G') (g : Mat ι κ) : Λ.Matched (fun n => F n ⊓ (G n).comap g) fun n => F' n ⊓ (G' n).comap g := by
  obtain ⟨_, _, f, V, V', X, X', Y, d, t, t', h⟩ := h
  obtain ⟨_, _, f', U, U', Z, Z', W, e, s, s', k⟩ := k
  let m := f'.comp .snd - (g.comp f).comp .fst
  refine ⟨_, inferInstance, f.comp .fst, Sum.elim V U, Sum.elim V' U', _, fun n => (X' n).prod (Z' n) ⊓ ker m, _, Sum.rec d e,
    (t.prod s).inf (Λ.to_bot.comap m), ((((continuous_comap _).tendsto _).comp t').inf_nhds (((continuous_comap _).tendsto _).comp s')).inf_nhds
      tendsto_const_nhds, fun n => ?_⟩
  obtain ⟨a, a', x, x'⟩ := h n; obtain ⟨b, b', y, y'⟩ := k n
  simp only [x, x', y, y']
  exact ⟨by in_class, by in_class, pres_fibre _ _ _ _ _ a b, pres_fibre _ _ _ _ _ a' b'⟩

protected theorem map (h : Λ.Matched F F') (g : Mat ι κ) : Λ.Matched (fun n => (F n).map g) fun n => (F' n).map g :=
  let ⟨_, _, f, V, V', X, X', Y, d, t, t', h⟩ := h
  ⟨_, _, g.comp f, V, V', X, X', Y, d, t, t', by simp [h, pres, Lin.Sub.map_map]⟩

protected theorem inf (h : Λ.Matched F F') (k : Λ.Matched H H') : Λ.Matched (fun n => F n ⊓ H n) fun n => F' n ⊓ H' n := by simpa using h.fibre k 1

protected theorem comap (h : Λ.Matched G G') (g : Mat ι κ) : Λ.Matched (fun n => (G n).comap g) fun n => (G' n).comap g := by
  simpa using matched_top.fibre h g

protected theorem prod (h : Λ.Matched F F') (k : Λ.Matched G G') : Λ.Matched (fun n => (F n).prod (G n)) fun n => (F' n).prod (G' n) :=
  (h.comap _).inf (k.comap _)

protected theorem sup (h : Λ.Matched F F') (k : Λ.Matched H H') : Λ.Matched (fun n => F n ⊔ H n) fun n => F' n ⊔ H' n := by
  simpa only [Lin.Sub.sup_eq_map] using (h.prod k).map _

protected theorem finsetInf {β : Type*} {s : Finset β} {F : β → ℕ → L.Sheaf ι} {F' : β → ℕ → L'.Sheaf ι} (h : ∀ a, Λ.Matched (F a) (F' a)) :
    Λ.Matched (fun n => s.inf (F · n)) fun n => s.inf (F' · n) := by
  induction s using Finset.cons_induction with
  | empty => exact matched_top
  | cons a s _ i => simpa only [Finset.inf_cons] using (h a).inf i

protected theorem left (h : Λ.Matched F F') : Λ.Matched (fun n => (F n).left κ) fun n => (F' n).left κ := .finsetInf fun _ => h.comap _
protected theorem right (h : Λ.Matched F F') : Λ.Matched (fun n => (F n).right κ) fun n => (F' n).right κ := .finsetInf fun _ => h.comap _

protected theorem move (h : Λ.Matched F F') (g) : Λ.Matched (fun n => move g (F n)) fun n => move g (F' n) :=
  let ⟨_, _, f, V, V', _, _, _, d, t, t', h⟩ := h
  ⟨_, _, f, V, V', _, _, _, d, t.perm g, ((perm g).continuous.tendsto _).comp t', by simp [h, pres]⟩

protected theorem twist (h : Λ.Matched F F') {U U'} (p : 0 ≤ U) (p' : 0 ≤ U') (m : (U, U') ∈ Λ.divs) :
    Λ.Matched (fun n => ideal U • F n) fun n => ideal U' • F' n :=
  let ⟨_, _, f, V, V', _, _, _, d, t, t', h⟩ := h
  ⟨_, _, f, (U + V ·), (U' + V' ·), _, _, _, fun k => ⟨add_nonneg p (d k).1, add_nonneg p' (d k).2.1, add_mem m (d k).2.2⟩, t, t',
    by simp [h, ideal_smul_pres, p, p', d]⟩

theorem tendsto_len (h : Λ.Matched F F') {U U'} (p : 0 ≤ U) (p' : 0 ≤ U') (m : (U, U') ∈ Λ.divs) :
    Tendsto (fun n => len (F n) ((ideal U).pow ι) - len (F' n) ((ideal U').pow ι)) 𝒰 (𝓝 0) := by
  obtain ⟨_, _, f, V, V', X, X', Y, d, t, t', h⟩ := h
  have k {U : ι → L.Div} {U' : ι → L'.Div} (m : ∀ i, (U i, U' i) ∈ Λ.divs) :=
    (((t.comap .fst).inf (Λ.to_bot.comap (f.comp .fst - .snd))).tendsto_vol (D := fun i => -Sum.elim V U i) (D' := fun i => -Sum.elim V' U' i)
      (Sum.rec (fun k => neg_mem (d k).2.2) fun i => neg_mem (m i))).sub (((continuous_vol fun i => -Sum.elim V' U' i).tendsto _).comp
        ((((continuous_comap .fst).tendsto _).comp t').inf_nhds (tendsto_const_nhds (x := Lin.Sub.ker (f.comp .fst - Mat.snd)))))
  convert (k (U := 0) (U' := 0) fun _ => zero_mem Λ.divs).sub (k fun _ => m) using 2 with n
  · obtain ⟨b, b', e, e'⟩ := h n
    rw [e, e', ← ideals_const, ← ideals_const, len_pres f (fun _ => p) (fun k => (d k).1) b, len_pres f (fun _ => p') (fun k => (d k).2.1) b']
    exact sub_sub_sub_comm ..
  · simp

end Matched
end GaussianFoundations.Motives.SubspaceLimitRule
