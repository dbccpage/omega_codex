import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.FiniteApproximation

noncomputable section

namespace SteinbergForms.Round
open CategoryTheory Cx Theory Filter Topology Matrix
open Fintype (card)

variable {σ : Type} {𝔅 : Bundles σ} {E F G X Z : Cx 𝔅} {H K : Theory 𝔅} {t u : ℝ} {n : ℕ}

theorem Cx.Born.tensor (a : F.Born t) (b : G.Born u) {v} (l : t + u ≤ v := by simp) : (F ⊠ G).Born v := fun i s => by
  simp; linarith [a i.1 s, b i.2 s]

theorem Cx.Pure.born {j} (p : F.Pure (fun _ => t) j) : F.Born (-t) := by simp [Cx.Born, p.width]

theorem Cx.eventually_born [Finite σ] (F : Cx 𝔅) (t : ℝ) : ∀ᶠ c : ℕ in atTop, F.Born (t + c) :=
  eventually_all.2 fun i => eventually_all.2 fun s => (tendsto_natCast_atTop_atTop.eventually_ge_atTop (-t - 𝔅.width (F.line i) s)).mono fun _ _ => by linarith

namespace Theory

structure HasKoszul (H : Theory 𝔅) (n : ℕ) : Prop where
  koszul (t : ℝ) (w : σ → ℝ) : 0 ≤ t → (∀ a, w a ∈ Set.Icc 0 t) → ∃ s : Sec 𝔅 t 1, card s.B.ι = 1 ∧
    (∀ F : Cx 𝔅, F.Born 0 → ((tensor · (cone s.x))^[n] H).h F ≤ 0) ∧ ∀ (K : Theory 𝔅) {F G : Cx 𝔅} (f : F ⟶ G), K.rank f s ≤ (K.twist 0 w).ρ f

structure Base (H : Theory 𝔅) (n : ℕ) : Prop extends H.HasKoszul n where
  cells (F : Cx 𝔅) : ∀ ε > 0, ∃ p : Part F, p.X.Born 0 ∧ (∀ i, p.X.deg i = 0) ∧ H.ρ (toMappingCone p.b) ≤ ε
  vanishes (F : Cx 𝔅) : (∀ i, F.deg i ≠ 0) → H.h F ≤ 0

theorem h_twist (K : Theory 𝔅) (j w) : (K.twist j w).h F = K.h (F ⊠ free (𝔅.O w) Unit (-j)) := congrArg K.ρ tensor_id

def Acyclic (K : Theory 𝔅) (F : Cx 𝔅) : Prop := ∀ j w, (K.twist j w).h F ≤ 0

theorem Acyclic.twist (h : K.Acyclic F) (j w) : (K.twist j w).Acyclic F := fun _ _ => by rw [twist_twist]; apply h

theorem Acyclic.ρ {v : F ⟶ G} (h : K.Acyclic (cone v)) : (∀ {X} (f : X ⟶ F), K.ρ (f ≫ v) = K.ρ f) ∧ ∀ {X} (f : G ⟶ X), K.ρ (v ≫ f) = K.ρ f := by
  have a : K.h _ ≤ 0 := K.twist_zero ▸ h 0 0
  have b : (K.tw (-1) 0).h _ ≤ 0 := h _ _
  simp only [h_cone, tw_tw, neg_add_cancel, add_zero, tw_zero] at a b
  refine ⟨fun f => (K.le_left ..).antisymm ?_, fun f => (K.le_right ..).antisymm ?_⟩
  · have := K.frobenius f (𝟙 _) v; simp at this; linarith [(K.tw (-1) 0).le_target v]
  · have := K.frobenius v (𝟙 _) f; simp at this; linarith [(K.tw 1 0).le_source v]

theorem exists_pullback (b : X ⟶ G) (v : F ⟶ G) : ∃ p : Part F, (∀ t, X.Born t → G.Born t → F.Born t → p.X.Born t) ∧
    ∀ K : Theory 𝔅, K.Acyclic (cone v) → K.h p.X ≤ K.h X ∧ K.ρ p.b = K.ρ b := by
  have m (F : Cx 𝔅) := F.one_maps
  let a : fib (b ≫ toMappingCone v) ⟶ F := hom (fromCols (fromCols 0 1) 0) (by
    rintro i ((j | j) | j); exacts [zero_mem _, Bundles.When.mono (m F i j) (by simp), zero_mem _]) (by blocks [])
  have n : Null (ker _ ≫ b - a ≫ v) := ⟨fromCols (fromCols 1 0) 0, by
    rintro i ((j | j) | j); exacts [Bundles.When.mono (m G i j) (by simp), zero_mem _, zero_mem _], by blocks [a, sub_eq_add_neg]⟩
  refine ⟨⟨a⟩, fun _ x g f => Sum.rec (Sum.rec g f) x, fun K h => ⟨?_, ?_⟩⟩
  · have : (K.tw (-1) 0).h _ ≤ 0 := h _ _
    have e := K.ρ_shiftMap (𝟙 (cone v)) (-1)
    rw [show shiftMap (𝟙 (cone v)) (-1) = 𝟙 _ from rfl] at e
    linarith [K.exact (exact_glue (fibre (b ≫ toMappingCone v))), K.le_source (inl (fibre (b ≫ toMappingCone v))), K.le_target (ker (b ≫ toMappingCone v))]
  rw [← h.ρ.1, ← K.congr n]
  have := K.ghost (exact_ker (b ≫ toMappingCone v)) (𝟙 _) b
  have z : K.h _ ≤ 0 := K.twist_zero ▸ h 0 0
  simp only [Category.id_comp] at this
  exact (K.le_right ..).antisymm (by linarith [K.le_target (b ≫ toMappingCone v)])

structure Extends (K H : Theory 𝔅) (n : ℕ) : Prop where
  passes : K.Passes n
  eq {F G : Cx 𝔅} (f : F ⟶ G) : F.Born 0 → G.Born 0 → K.ρ f = H.ρ f
  early {F : Cx 𝔅} (p : Part F) (t : ℝ) : ∃ (G : Cx 𝔅) (q : Part G) (u : p.X ⟶ q.X) (v : F ⟶ G),
    q.X.Born t ∧ G.Born t ∧ u ≫ q.b = p.b ≫ v ∧ K.Acyclic (cone u) ∧ K.Acyclic (cone v)

theorem h_tensor (K : Theory 𝔅) : (K.tensor Z).h F = (K.tensor F).h Z := K.comm ..

theorem HasKoszul.resolution (h : H.HasKoszul n) (c : ℕ) : ∃ (Z : Cx 𝔅) (v : 𝔅.unit ⟶ Z), Z.Born (-c) ∧ ∀ F : Cx 𝔅, F.Born 0 → (H.tensor (cone v)).h F ≤ 0 := by
  obtain ⟨s, o, k, -⟩ := h.koszul c 0 (by simp) (by simp)
  obtain ⟨a, e⟩ := Fintype.card_eq_one_iff.1 (show card s.A.ι = 1 by simpa [o] using s.ratio)
  have (n : ℕ) : ∃ (Z : Cx 𝔅) (o : Z.ι), 𝔅.width (Z.line o) = 0 ∧ Z.deg o = -1 ∧ (∀ i ≠ o, 0 ≤ Z.deg i ∧ ∀ s, c ≤ 𝔅.width (Z.line i) s) ∧
      H.tensor Z = ((tensor · (cone s.x))^[n] H).tw (1 - n) 0 := by
    induction n with
    | zero => exact ⟨𝔅.unit.shift 1, (), by simp⟩
    | succ n i =>
      obtain ⟨Z, o, w, d, r, k⟩ := i
      refine ⟨(cone s.x).shift (-1) ⊠ Z, (.inr a, o), by simp [w, s.source.width], by simp [d, s.source.deg], ?_, ?_⟩
      · rintro ⟨b | b, i⟩ <;> obtain rfl | x := eq_or_ne i o <;> simp [s.source.width, s.source.deg, s.target.width, s.target.deg, w, d, e]
        exacts [⟨by have := (r i x).1; omega, fun s => c.cast_nonneg.trans ((r i x).2 s)⟩, r i]
      · simp [tensor_tensor, k, Function.iterate_succ_apply', -Function.iterate_succ]; congr 1; ring
  obtain ⟨Z, o, w, d, r, e⟩ := this n
  obtain ⟨M, u⟩ := Finite.exists_le Z.deg
  obtain ⟨δ, ⟨l⟩⟩ := Within.exists_cone (Z := Z) (A := Z.sorted.part 0 (M + 1)) (C := free ⟨_, Z.one_mem o⟩ Unit (-1)) (a := Subtype.val) (c := fun _ => o)
    { inj := Subtype.val_injective } ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ => d, fun _ _ => by_contra fun n => by simpa using (Z.d_mem o o).2 n⟩
    (fun i _ => ⟨by grind, by_contra fun n => by have := (Z.d_mem _ _).2 n; have := i.2; omega⟩)
    fun i => (ne_or_eq i o).imp (fun n => ⟨⟨i, (r i n).1, Int.lt_add_one_iff.2 (u i)⟩, rfl⟩) fun e => ⟨(), e.symm⟩
  have p : ((free ⟨_, Z.one_mem o⟩ Unit (-1)).shift (-1)).Pure 0 0 := ⟨fun _ => w, fun _ => rfl⟩
  have : IsIso (pure_unit.map p 1) := ⟨p.map pure_unit 1, by constructor <;> rw [Pure.map_comp, Matrix.one_mul, Pure.map_one]⟩
  refine ⟨_, pure_unit.map p 1 ≫ δ, fun i => by simpa using (r i (by grind)).2, fun F b => ?_⟩
  rw [h_tensor, h_cone, iso_comp, iso_comp, show Theory.h _ 𝔅.unit = Theory.h _ _ from (comp_iso _ _ (pure_unit.map p 1)).symm.trans
    ((congrArg _ (by simp)).trans (iso_comp _ (pure_unit.map p 1) (𝟙 _))), ← h_cone, h_like _ l, h_tensor, e]
  exact (h_twist ..).trans_le (k _ (b.tensor (pure_free ..).born))

theorem HasKoszul.exists_extends [Finite σ] (h : H.HasKoszul n) : ∃ K : Theory 𝔅, K.Extends H n := by
  choose Z v born zero using h.resolution
  have same (c) {F G : Cx 𝔅} (f : F ⟶ G) (a : F.Born 0) (b : G.Born 0) : (H.tensor (Z c)).ρ f = H.ρ f := by
    have x := (H.tri_cone (v c)).snd.ρ_le f
    have y := (H.tri_cone (v c)).fst f (𝟙 _)
    have z : ((H.tensor (cone (v c))).tw (-1) 0).h G ≤ 0 := (h_twist ..).trans_le (zero c _ (b.tensor (pure_free ..).born))
    simp at x y; linarith [zero c F a]
  have stable {c d : ℕ} {F G : Cx 𝔅} (f : F ⟶ G) (a : F.Born (0 + c)) (b : G.Born (0 + c)) (l : c ≤ d) : (H.tensor (Z d)).ρ f = (H.tensor (Z c)).ρ f :=
    (same c _ (a.tensor (born d) (by simpa)) (b.tensor (born d) (by simpa))).symm.trans
      ((H.right_comm ..).trans (same d _ (a.tensor (born c)) (b.tensor (born c))))
  obtain ⟨K, t⟩ := exists_limit (hyperfilter ℕ) (fun c => H.tensor (Z c)) fun F =>
    have ⟨c, b⟩ := (F.eventually_born 0).exists; ⟨_, Nat.hyperfilter_le_atTop ((eventually_ge_atTop c).mono fun _ l => (stable _ b b l).le)⟩
  have eq {c : ℕ} {F G : Cx 𝔅} (f : F ⟶ G) (a : F.Born (0 + c)) (b : G.Born (0 + c)) : K.ρ f = (H.tensor (Z c)).ρ f :=
    tendsto_nhds_unique (t f) ((tendsto_atTop_of_eventually_const fun _ => stable f a b).mono_left Nat.hyperfilter_le_atTop)
  have kill {Y} (h : ∀ F : Cx 𝔅, F.Born 0 → (H.tensor Y).h F ≤ 0) (F) : (K.tensor Y).h F ≤ 0 := by
    obtain ⟨c, a, b⟩ := (((F ⊠ Y).eventually_born 0).and (F.eventually_born 0)).exists
    exact ((eq _ a a).trans (H.right_comm ..)).trans_le ((le_source (H.tensor Y) _).trans (h _ (b.tensor (born c))))
  refine ⟨K, fun t w l => ?_, fun f a b => (eq (c := 0) f (by simpa) (by simpa)).trans (same 0 f a b), fun {F} p t => ?_⟩
  · obtain ⟨s, o, k, r⟩ := h.koszul |t| w (abs_nonneg t) fun a => (l a).imp_right (·.trans (le_abs_self t))
    let s : Sec 𝔅 t 1 := { s with target := by convert s.target using 2 with a; rw [abs_of_nonneg ((l a).1.trans (l a).2)] }
    have (n : ℕ) : ∀ Y, (∀ F : Cx 𝔅, F.Born 0 → ((tensor · (cone s.x))^[n] (H.tensor Y)).h F ≤ 0) → Nil s n (K.tensor Y) := by
      induction n with
      | zero => exact @kill
      | succ n i => exact fun Y => by simpa [Nil, cut, o, s, tensor_tensor] using i (cone s.x ⊠ Y)
    exact ⟨s, by simpa using this n 𝔅.unit (by simpa using k), r⟩
  obtain ⟨c, a, b⟩ := ((p.X.eventually_born t).and (F.eventually_born t)).exists
  obtain ⟨g, x, y, e⟩ := (p.X.eventually_undoes.and (F.eventually_undoes.and (eventually_mat (mat p.b)))).exists
  have A {F : Cx 𝔅} (x : Undoes g F) : K.Acyclic (cone (inv x.like.map ≫ moveMap g (𝟙 F ⊡ v c))) := fun j w => by
    have : ((K.twist j w).tensor (cone (v c))).h F ≤ 0 := by rw [twist_tensor, h_twist]; exact kill (zero c) _
    rw [h_tensor, h_cone, ← tw_tensor] at this
    simp only [Theory.h, tensor_ρ, ← comm _ (𝟙 F), unit] at this
    rwa [h_cone, iso_comp, iso_comp, move, move, Theory.h, ← moveMap_id, move, ← tensor_id]
  refine ⟨_, ⟨moveMap g (p.b ⊡ 𝟙 (Z c))⟩, _, _, by simpa [Cx.Born] using a.tensor (born c) (v := t), by simpa [Cx.Born] using b.tensor (born c) (v := t), ?_, A x, A y⟩
  rw [Category.assoc, IsIso.inv_comp_eq, reassoc_of% x.like.comm y.like (moveMap g (p.b ⊡ 𝟙 _)) p.b (by simp [e])]
  simp [← moveMap_comp]

namespace Extends
variable (e : K.Extends H n)
include e

theorem dim : K.Dim n := e.passes.dim

theorem twist (f : F ⟶ G) (a : F.Born t) (b : G.Born t) (j) {w : σ → ℝ} (l : ∀ s, t ≤ w s) : (K.twist j w).ρ f = (H.twist j w).ρ f :=
  have : (free (𝔅.O w) Unit (-j)).Born (-t) := by simpa [Cx.Born]
  e.eq _ (a.tensor this) (b.tensor this)

theorem exists_born (p : Part F) (b : F.Born t) :
    ∃ q : Part F, q.X.Born t ∧ ∀ j t, (K.tw j t).h q.X ≤ (K.tw j t).h p.X ∧ (K.tw j t).h (cone q.b) ≤ (K.tw j t).h (cone p.b) := by
  obtain ⟨G, q, u, v, x, y, c, a, k⟩ := e.early p t
  obtain ⟨r, born, h⟩ := exists_pullback q.b v
  have (j t : _) : (K.tw j t).h r.X ≤ (K.tw j t).h p.X ∧ (K.tw j t).ρ r.b = (K.tw j t).ρ p.b := by
    have a : (K.tw j t).Acyclic _ := a.twist _ _
    have k : (K.tw j t).Acyclic _ := k.twist _ _
    convert h _ k using 2
    · rw [Theory.h, Theory.h, ← a.ρ.1, ← a.ρ.2 (𝟙 _)]; simp
    · rw [← k.ρ.1, ← c, a.ρ.2]
  exact ⟨r, born t x y b, fun j t => ⟨(this j t).1, by simp [h_cone, this]⟩⟩

theorem cells (h : H.Base n) : K.Cells := fun j t F ε z => by
  have key {F : Cx 𝔅} (b : F.Born t) : ∃ p : Part F, (∀ i > j, ∀ u ≥ t, (K.tw i u).h p.X ≤ 0) ∧ (K.tw j t).ρ (toMappingCone p.b) ≤ ε ∧ p.X.Born t ∧ ∀ i, p.X.deg i = j := by
    have l := pure_free (𝔅 := 𝔅) (fun _ => t) Unit (-j)
    have m := pure_free (𝔅 := 𝔅) (fun _ => -t) Unit (- -j)
    have o := l.tensor m (u := 0) (k := 0) (by ext; simp)
    obtain ⟨p, a, d, u⟩ := h.cells (F ⊠ free (𝔅.O fun _ => t) Unit (-j)) ε z
    obtain ⟨g, x⟩ := F.eventually_undoes.exists
    let i := 𝟙 F ⊡ o.map pure_unit (.of 1)
    have : IsIso i := ⟨𝟙 F ⊡ pure_unit.map o (.of 1), by
      constructor <;> rw [tensor_comp, Pure.map_comp, Category.id_comp, ← tensor_id]; exacts [congrArg _ o.map_one, congrArg _ pure_unit.map_one]⟩
    let q : Part F := ⟨moveMap g (moveMap α (p.b ⊡ 𝟙 _) ≫ (Cx.assoc ..).map ≫ i) ≫ x.like.map⟩
    have B : q.X.Born t := by simpa [q, Cx.Born] using a.tensor m.born (v := t)
    have D (i : q.X.ι) : q.X.deg i = j := by simp [q, d]
    refine ⟨q, fun i v u w => (e.twist _ B B i fun _ => w).trans_le ((H.le_source _).trans (h.vanishes _ fun a => by have := D a.1; dsimp only; omega)), ?_, B, D⟩
    have r : (K.tw j t).ρ q.b = ((K.tw j t).tw (-j) (-t)).ρ p.b := by simp only [q, comp_iso, move]; rfl
    have s : (K.tw j t).h F = H.h _ := (congrArg K.ρ tensor_id).trans (e.eq _ (b.tensor l.born) (b.tensor l.born))
    simp only [tw_tw, add_neg_cancel, tw_zero, e.eq p.b a (b.tensor l.born)] at r
    linarith [H.exact (exact_cokernel₂ p.b), (K.tw j t).exact (exact_cokernel₂ q.b)]
  by_cases b : F.Born t
  · simpa only [b, true_imp_iff] using key b
  obtain ⟨G, _, _, v, -, y, -, -, k⟩ := e.early (F := F) .zero t
  obtain ⟨q, low, u, -⟩ := key y
  obtain ⟨r, -, h⟩ := exists_pullback q.b v
  have k i u : (K.tw i u).Acyclic (cone v) := k.twist _ _
  refine ⟨r, fun i x u y => (h _ (k i u)).1.trans (low i x u y), ?_, by simp [b]⟩
  linarith [(h _ (k j t)).2, (K.tw j t).exact (exact_cokernel₂ q.b), (K.tw j t).exact (exact_cokernel₂ r.b), (k j t).ρ.1 (𝟙 F), (K.tw j t).le_target (𝟙 F ≫ v)]

end Extends
end Theory
end SteinbergForms.Round
