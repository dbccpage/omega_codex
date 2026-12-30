import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SubquotientRanks

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Compare

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms RamanujanBound Filter Topology Submodule
open Grand.Variety (ev od commute_evenEmbedding_oddEmbedding)
open Matrix (single)
open scoped ENNReal

theorem gauge_nilpotent {Λ V : Type} [Ring Λ] [AddCommGroup V] [Module Λ V] (G : Gauge Λ) (e : Matrix (Fin 2) (Fin 2) ℚ →+* Module.End Λ V) {f g : Module.End Λ V}
    {A B : Submodule Λ V} (cf : ∀ m, Commute f (e m)) (cg : ∀ m, Commute g (e m)) (a : ∀ m, A ≤ A.comap (e m)) (b : ∀ m, B ≤ B.comap (e m)) :
    G (A.map f) B + G (A.map f ⊔ (A ⊓ B.comap f).map g) B ≤ 2 * G (A.map (f + e (single 0 1 1) * g)) B := by
  have mul (i j k l v) : e (single i j 1) (e (single k l 1) v) = if j = k then e (single i l 1) v else 0 := by
    rw [← Module.End.mul_apply, ← map_mul]; split <;> simp_all
  have half {Y W : Submodule Λ V} (k) (l : ∀ i, Y ≤ (W ⊔ B).comap (e (single k i 1))) : G Y B ≤ 2 * G W B := by
    have le : Y ≤ ⨆ i, (W ⊔ B).map (e (single i k 1)) := fun v m => by
      have : ∑ i, e (single i i 1) v = v := by rw [← LinearMap.sum_apply, ← map_sum, Matrix.sum_single_one, map_one]; rfl
      exact this ▸ sum_mem fun i _ => mem_iSup_of_mem i ⟨_, l i m, by simp [mul]⟩
    exact (G.mono_left le).trans ((G.iSup_le_sum ..).trans ((Finset.sum_le_sum fun i _ => (G.anti_right (map_le_iff_le_comap.2 (b _))).trans (G.map_le ..)).trans (by simp)))
  replace cf (m v) : f (e m v) = e m (f v) := congr($(cf m) v)
  replace cg (m v) : g (e m v) = e m (g v) := congr($(cg m) v)
  rw [← G.map_add_comap _ (b (single 1 1 1)) (A.map (f + _)), mul_add]
  refine add_le_add (half 1 fun i => map_le_iff_le_comap.2 fun v m => mem_sup_left ⟨_, ⟨_, a (single 1 i 1) m, rfl⟩, by simp [cf, cg, mul]⟩) (half 0 fun i => sup_le
    (map_le_iff_le_comap.2 fun v m => mem_sup_left ⟨⟨_, a (single 0 i 1) m, by simp [cf, cg, mul]⟩, by simp [mul]⟩) (map_le_iff_le_comap.2 fun v m => ?_))
  have k : e (single 1 i 1) (f v) ∈ B := b _ m.2
  exact mem_sup.2 ⟨_, ⟨⟨_, a (single 1 i 1) m.1, rfl⟩, by simpa [cf, cg, mul]⟩, _, neg_mem k, by simp [cf, cg, mul]⟩

variable {F ι α : Type} [OpField F] {𝒰 : Ultrafilter ι} {R V : ι → Type} [∀ i, Ring (R i)] [∀ i, BigLength (R i)] [∀ i, Gauged (R i)] [∀ i, AddCommGroup (V i)]
  [∀ i, Module (R i) (V i)] {y : ∀ i, F →+* Module.End (R i) (V i)} {Γ : ℝ → ∀ i, Submodule (R i) (V i)} {A B : ∀ i, Submodule (R i) (V i)} {δ ε : ℝ≥0∞} {t : ℝ}

def zone : ℕ → F →+* F
  | 0 => ev
  | n + 1 => .comp od (zone n)

theorem apart_zone (s t : F) : ∀ {j k}, j < k → zone j s ⫫ zone k t
  | 0, _ + 1, _ => Grand.Variety.evenEmbedding_apart_oddEmbedding ..
  | j + 1, k + 1, l => by
    obtain ⟨g, e⟩ := Grand.Variety.exists_move_on TestsBoundedBy.odd (Set.toFinite {zone j s, zone k t}).countable
    convert (apart_zone s t (Nat.lt_of_succ_lt_succ l)).smul g <;> exact e _ (by simp)

theorem exists_zone (s : F) : ∀ n, ∃ g : 𝔖, g • zone n s = ev s
  | 0 => ⟨1, one_smul ..⟩
  | n + 1 => let ⟨g, e⟩ := exists_zone s n; let ⟨h, (k : zone (n + 1) s = _)⟩ := exists_move_eq TestsBoundedBy.odd (zone n s); ⟨g * h⁻¹, by simpa [k, mul_smul]⟩

def Fresh (n : ℕ) (w : ι → F) : Prop := ∀ k, k = 0 ∨ n < k → ∀ (i) (s : F), w i ⫫ zone k s

theorem Fresh.mono {m n} {w : ι → F} (h : Fresh m w) (l : m ≤ n) : Fresh n w := fun k _ => h k (by lia)

theorem Fresh.mul {n} {v w : ι → F} (h : Fresh n v) (k : Fresh n w) : Fresh n (v * w) := fun j l i s => (h j l i s).mul (k j l i s)

theorem fresh_zone (n) (c : ι → F) : Fresh (n + 1) (zone (n + 1) <| c ·) := fun _ l _ _ => l.elim (fun _ => (apart_zone _ _ (by lia)).symm) (apart_zone _ _)

theorem gap_le_gap {A' B' : ∀ i, Submodule (R i) (V i)} (l : ∀ i, Gauged.gauge (A i) (B i) ≤ Gauged.gauge (A' i) (B' i)) : gap 𝒰 A B ≤ gap 𝒰 A' B' :=
  le_of_tendsto_of_tendsto' (tendsto_gap ..) (tendsto_gap ..) l

theorem gap_finset (s : Finset α) (A : α → ∀ i, Submodule (R i) (V i)) (B) : gap 𝒰 (fun i => s.sup (A · i)) B ≤ ∑ a ∈ s, gap 𝒰 (A a) B :=
  le_of_tendsto_of_tendsto' (tendsto_gap ..) (tendsto_finsetSum _ fun _ _ => tendsto_gap ..) fun _ => Gauge.finsetSup_le ..

variable (y) in
abbrev image (c : ι → F) (A : ∀ i, Submodule (R i) (V i)) (i : ι) := (A i).map (y i (c i))

variable (𝒰 y Γ) in
structure Letters where
  sec : ℝ → Set (ι → F)
  base : ι → ℝ → Set F
  e : Matrix (Fin 2) (Fin 2) ℚ →+* F
  const (m) : (fun _ => e m) ∈ sec 0 ∧ ∀ i, e m ∈ base i 0
  mono : Monotone sec
  nonneg {t c} : c ∈ sec t → 0 ≤ t
  add {t c d} : c ∈ sec t → d ∈ sec t → c + d ∈ sec t
  mul {a b c d} : c ∈ sec a → d ∈ sec b → c * d ∈ sec (a + b)
  copy (J) {t c} : c ∈ sec t → (move J <| c ·) ∈ sec t
  base_mono (i) : Monotone (base i)
  base_mul {i a b s t} : s ∈ base i a → t ∈ base i b → s * t ∈ base i (a + b)
  base_copy (J) {i t s} : s ∈ base i t → move J s ∈ base i t
  swap (i) (g : 𝔖) (x : ℕ → F) : ∃ u : Fˣ, u.1 ∈ base i 0 ∧ u⁻¹.1 ∈ base i 0 ∧ ∀ n, u * x n = g • x n * u
  exact {i t s} (a) : s ∈ base i t → Γ a i ≤ (Γ (t + a) i).comap (y i s)
  keeps {t c a b} : c ∈ sec t → t + a < b → gap 𝒰 (image y c (Γ a)) (Γ b) = 0
  bounded (a) : gap 𝒰 (Γ a) ⊥ ≠ ∞

namespace Letters

variable (L : Letters 𝒰 y Γ)

theorem zone_mem {c} (m : c ∈ L.sec t) : ∀ n, (zone n <| c ·) ∈ L.sec t
  | 0 => L.copy _ m
  | n + 1 => L.copy _ (zone_mem m n)

theorem zone_base {i s} (m : s ∈ L.base i t) : ∀ n, zone n s ∈ L.base i t
  | 0 => L.base_copy _ m
  | n + 1 => L.base_copy _ (zone_base m n)

theorem exists_greatest (pos : 0 ≤ t) (stable : ∀ i, ∀ s ∈ L.base i 0, A i ≤ (A i).comap (y i s) ∧ B i ≤ (B i).comap (y i s))
    (bound : ∀ c ∈ L.sec t, gap 𝒰 (image y c A) B ≤ δ) (fin : δ ≠ ∞) (z : ε ≠ 0) : ∃ w ∈ L.sec t, (∀ᶠ n in atTop, Fresh n w) ∧
      ∀ c ∈ L.sec t, ∀ n, Fresh n c → gap 𝒰 (image y c fun i => A i ⊓ (B i).comap (y i (w i))) (image y w A ⊔ B) ≤ ε := by
  let T := {w // w ∈ L.sec t ∧ ∀ᶠ n in atTop, Fresh n w}
  have : Nonempty T := ⟨_, L.mono pos (L.const 0).1, .of_forall fun _ _ _ _ _ => .of_fixed (by simp)⟩
  have top := ENNReal.lt_add_right (ne_top_of_le_ne_top fin (iSup_le fun w : T => bound _ w.2.1)) (ENNReal.half_pos z).ne'
  obtain ⟨⟨w, m, off⟩, top⟩ := lt_iSup_iff.1 (top.trans_eq (ENNReal.iSup_add _))
  refine ⟨w, m, off, fun c mem j old => ?_⟩
  obtain ⟨n, k, l⟩ := (off.and (eventually_ge_atTop j)).exists
  let v : T := ⟨_, L.add m (zero_add t ▸ L.mul (L.zone_mem (L.const (single 0 1 1)).1 (n + 1)) mem), (off.and (eventually_gt_atTop n)).mono fun _ h a b i s =>
    (h.1 a b i s).add (((fresh_zone n fun _ => _).mul (old.mono (by lia))).mono h.2 a b i s)⟩
  have key : gap 𝒰 (image y w A) B + gap 𝒰 (image y w A ⊔ image y c fun i => A i ⊓ (B i).comap (y i (w i))) B ≤ 2 * gap 𝒰 (image y v.1 A) B :=
    le_of_tendsto_of_tendsto' ((tendsto_gap ..).add (tendsto_gap ..)) (ENNReal.Tendsto.const_mul (tendsto_gap ..) (by simp)) fun i => by
      have s (m) := stable i _ (L.zone_base ((L.const m).2 i) (n + 1))
      simpa [v, image] using gauge_nilpotent Gauged.gauge ((y i).comp ((zone (n + 1)).comp L.e)) (fun _ => (k (n + 1) (by simp) i _).commute.map (y i))
        (fun _ => (old (n + 1) (by lia) i _).commute.map (y i)) (s · |>.1) (s · |>.2)
  grw [gap_sup, (le_iSup (fun w : T => gap 𝒰 (image y w.1 A) B) v).trans top.le, mul_add, ENNReal.mul_div_le, ← add_assoc, ← two_mul] at key
  exact ENNReal.le_of_add_le_add_left (ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top fin (bound _ m))) key

theorem exists_words (S : Finset (ℝ × (ι → F))) (mem : ∀ c ∈ S, c.2 ∈ L.sec c.1) (n : ℕ) : ∃ W : ℕ → Finset (ℝ × (ι → F)), Monotone W ∧ (0, 1) ∈ W 0 ∧
    (∀ j, (W j).card ≤ (1 + S.card) ^ j) ∧ ∀ j, ∀ w ∈ W j, (w.2 ∈ L.sec w.1 ∧ Fresh (n + j) w.2) ∧ ∀ c ∈ S, (c.1 + w.1, (zone (n + j + 1) <| c.2 ·) * w.2) ∈ W (j + 1) := by
  classical
  refine ⟨Nat.rec {(0, 1)} fun j W => W ∪ .image₂ (fun c w => (c.1 + w.1, (zone (n + j + 1) <| c.2 ·) * w.2)) S W, monotone_nat_of_le_succ fun _ => Finset.subset_union_left,
    Finset.mem_singleton_self _, Nat.rec le_rfl fun j ih => (Finset.card_union_le ..).trans ((add_le_add ih ((Finset.card_image₂_le ..).trans (Nat.mul_le_mul_left _ ih))).trans_eq (by rw [Nat.pow_succ]; ring)),
    fun j w m => ⟨?_, fun c k => Finset.mem_union_right _ (Finset.mem_image₂_of_mem k m)⟩⟩
  induction j generalizing w with
  | zero => exact Finset.mem_singleton.1 m ▸ ⟨by simpa using! (L.const 1).1, fun _ _ _ _ => .of_fixed (by simp)⟩
  | succ j ih =>
    obtain m | m := Finset.mem_union.1 m
    · exact (ih w m).imp_right (·.mono (by lia))
    obtain ⟨c, k, w, o, rfl⟩ := Finset.mem_image₂.1 m
    exact ⟨L.mul (L.zone_mem (mem c k) _) (ih w o).1, (fresh_zone (n + j) c.2).mul ((ih w o).2.mono (by lia))⟩

structure IsGrid (𝓣 : Finset ℝ) (δ : ℝ≥0∞) (Φ : ℝ → ℝ → ∀ i, Submodule (R i) (V i)) : Prop where
  nonneg : ∀ t ∈ 𝓣, 0 ≤ t
  finite : δ ≠ ∞
  base : ∀ a ∈ 𝓣, ∀ b ∈ 𝓣, ∀ c ∈ 𝓣, b = c ∨ a = b ∨ a = c → ∀ i, ∀ s ∈ L.base i (c - b), Φ a b i ≤ (Φ a c i).comap (y i s)
  defect : ∀ r ∈ 𝓣, ∀ t ∈ 𝓣, ∀ b ∈ 𝓣, b = r ∨ b = t → ∀ c ∈ L.sec (t - r), gap 𝒰 (image y c (Φ r b)) (Φ t b) ≤ δ

structure Follows (𝓣 : Finset ℝ) (δ : ℝ≥0∞) (Φ : ℝ → ℝ → ∀ i, Submodule (R i) (V i)) (τ : ℝ) (Z : ℝ × ℝ → ∀ i, Submodule (R i) (V i)) : Prop where
  mono : Monotone Z
  base {i t s} (a b) : s ∈ L.base i t → Z (a, b) i ≤ (Z (a, t + b) i).comap (y i (ev s))
  le (p) : Z p ≤ Γ (p.2 + (τ + 1))
  long : ∀ t ∈ 𝓣, gap 𝒰 (Φ t t ⊓ Γ t) (Z (t, t)) ≤ 𝓣.card * δ
  short : ∀ t ∈ 𝓣, gap 𝒰 (Z (t, t)) (Φ t t) ≤ 𝓣.card * (δ + δ)

set_option maxHeartbeats 600000 in
variable {L} in
theorem IsGrid.exists_follows {𝓣 Φ} (h : L.IsGrid 𝓣 δ Φ) (pos : δ ≠ 0) {τ : ℝ} (_ : 0 ≤ τ) (S : Finset (ℝ × (ι → F))) (mem : ∀ c ∈ S, c.2 ∈ L.sec c.1) (G : Finset (ℝ × ℝ)) (z : ε ≠ 0) :
    ∃ Z, L.Follows 𝓣 δ Φ τ Z ∧ ∀ c ∈ S, ∀ p ∈ G, c.1 + p.1 ≤ τ → gap 𝒰 (image y (ev <| c.2 ·) (Z p)) (Z (c.1 + p.1, p.2)) ≤ ε := by
  classical
  let T := Finset.image₂ (fun c p => (c.1 + p.1, p.2)) S G
  obtain ⟨J, many⟩ := ENNReal.exists_nat_mul_gt z (ENNReal.sum_ne_top (s := T).2 fun p _ => L.bounded (p.1 + p.2 + 1))
  choose! w sec good using fun (r t : 𝓣) (l : r ≤ t) => L.exists_greatest (ε := δ / ((1 + S.card) ^ J : ℕ)) (sub_nonneg.2 (show r.1 ≤ t from l))
    (fun i s m => ⟨h.base r r.2 t t.2 t t.2 (.inl rfl) i s (by simpa), h.base t t.2 t t.2 t t.2 (.inl rfl) i s (by simpa)⟩) (h.defect r r.2 t t.2 t t.2 (.inr rfl)) h.finite (by simpa)
  obtain ⟨n, off⟩ := (eventually_all.2 fun r => eventually_all.2 fun t => eventually_imp_distrib_left.2 (good r t · |>.1)).exists
  obtain ⟨W, mono, one, card, word⟩ := L.exists_words S mem n
  let B (i b) := {s ∈ L.base i b | ∀ r t, r ≤ t → Commute (w r t i) s}
  let U₀ (r : 𝓣) (i) := Φ r r i ⊓ Γ r i ⊓ ⨅ t : Set.Ici r, (Φ t r i).comap (y i (w r t i))
  let U (r : 𝓣) (b i) := ⨆ s ∈ B i (b - r), (U₀ r i).map (y i s)
  have span {r : 𝓣} {b i Y} (l : ∀ s ∈ B i (b - r), ∀ v ∈ U₀ r i, y i s v ∈ Y) : U r b i ≤ Y := iSup₂_le fun s m => map_le_iff_le_comap.2 (l s m)
  have gen {r : 𝓣} {b i s v} (m : s ∈ B i (b - r)) (k : v ∈ U₀ r i) : y i s v ∈ U r b i := mem_iSup_of_mem s (mem_iSup_of_mem m ⟨v, k, rfl⟩)
  clear_value U
  obtain ⟨Y, eq⟩ : ∃ Y : ℕ → ℝ × ℝ → ∀ i, Submodule (R i) (V i), ∀ j p, Y j p = fun i =>
    Finset.univ.sup fun r : 𝓣 => {x ∈ W j | x.1 ≤ p.1 - r}.sup fun x => image y x.2 (U r p.2) i := ⟨_, fun _ _ => rfl⟩
  have iff {j} {p : ℝ × ℝ} {i} {K : Submodule (R i) (V i)} : Y j p i ≤ K ↔ ∀ r : 𝓣, ∀ x ∈ W j, x.1 ≤ p.1 - r.1 → U r p.2 i ≤ K.comap (y i (x.2 i)) := by
    simp only [eq, image, Finset.sup_le_iff, Finset.mem_univ, Finset.mem_filter, true_imp_iff, and_imp, Submodule.map_le_iff_le_comap]
  have out {j p i K} := (@iff j p i K).2
  have into {r : 𝓣} {j} {a b : ℝ} {i x} {v : V i} (m : x ∈ W j) (l : x.1 ≤ a - r.1) (k : v ∈ U r b i) := Submodule.mem_comap.1 ((@iff j (a, b) i _).1 le_rfl r x m l k)
  have sum {j p K e f} (l : ∀ r : 𝓣, ∃ K', gap 𝒰 K' K ≤ f ∧ ∀ c ∈ L.sec (Prod.fst p - r.1), Fresh (n + j) c → gap 𝒰 (image y c (U r p.2)) K' ≤ e) :
      gap 𝒰 (Y j p) K ≤ 𝓣.card * ((W j).card * e + f) := by
    rw [eq]
    have first := gap_finset (𝒰 := 𝒰) .univ (fun (r : 𝓣) i => {x ∈ W j | x.1 ≤ p.1 - r.1}.sup fun x => image y x.2 (U r p.2) i) K
    refine le_trans (le_of_eq_of_le rfl first) ((Finset.sum_le_card_nsmul _ _ ((W j).card * e + f) fun r _ => ?_).trans_eq (by rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]))
    obtain ⟨K', k, l⟩ := l r
    have next := gap_finset (𝒰 := 𝒰) {x ∈ W j | x.1 ≤ p.1 - r.1} (fun x => image y x.2 (U r p.2)) K'
    refine (gap_triangle _ K' K).trans (add_le_add (next.trans ?_) k)
    grw [Finset.sum_le_card_nsmul _ _ e fun x m => have m := Finset.mem_filter.1 m; l x.2 (L.mono m.2 (word j x m.1).1.1) (word j x m.1).1.2, nsmul_eq_mul, Finset.card_filter_le]
  clear eq iff
  have inside (j p b) (l : p.1 + p.2 < b) : gap 𝒰 (Y j p) (Γ b) = 0 := le_zero_iff.1 <| (sum (e := 0) fun r => ⟨_, gap_self.le, fun c m _ =>
    le_trans (gap_mono (fun i => map_mono (span fun s k v o => L.exact r k.1 o.1.2)) le_rfl)
      (L.keeps (a := p.2 - r + r) m (by linarith [h.nonneg r r.2])).le⟩).trans_eq (by simp)
  obtain ⟨j, early, flat⟩ : ∃ j ∈ Finset.range J, ∑ p ∈ T, gap 𝒰 (Y (j + 1) p) (Y j p) < ε := Finset.exists_lt_of_sum_lt <| by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun p _ => ?_).trans_lt (many.trans_eq (by simp))
    refine le_trans ?_ ((gap_triangle (Y J p) _ ⊥).trans_eq (by rw [inside J p _ (lt_add_one _), zero_add]))
    exact le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun _ _ => tendsto_gap ..) (tendsto_gap ..) fun i =>
      (Gauge.sum_chain' _ (X := (Y · p i)) (fun _ _ l => out fun _ x m k _ => into (mono l m) k) J).trans_le (Gauge.anti_right _ bot_le)
  have step {i t s} (a b) (m : s ∈ B i t) (comm : ∀ x ∈ W j, Commute (x.2 i) s) : Y j (a, b) i ≤ (Y j (a, t + b) i).comap (y i s) := out fun e x k l => span fun r o v u => by
    convert into k l (gen ⟨L.base_mono i (add_sub_assoc ..).ge (L.base_mul m.1 o.1), fun r t l => (m.2 r t l).mul_right (o.2 r t l)⟩ u) using 0
    simp only [Submodule.mem_comap, ← Module.End.mul_apply, ← map_mul, (comm x k).left_comm]
  refine ⟨fun p => Y j p ⊓ Γ (p.2 + (τ + 1)), ⟨fun p q l i => inf_le_inf ?_ fun v m => ?_, fun {i t s} a b m => ?_,
    fun _ => inf_le_right, fun t m => ?_, fun t m => ?_⟩, fun c m p k l => ?_⟩
  · exact out fun r x m k => span fun s o v u => into m (k.trans (sub_le_sub_right l.1 _)) (gen ⟨L.base_mono i (sub_le_sub_right l.2 _) o.1, o.2⟩ u)
  · simpa only [sub_add_cancel, map_one] using! L.exact (i := i) _ (L.base_mono i (sub_nonneg.2 (add_le_add_left l.2 (τ + 1))) ((L.const 1).2 i)) m
  · simp only [Pi.inf_apply, Submodule.comap_inf, add_assoc t b]
    exact inf_le_inf (step a b ⟨L.base_copy _ m, fun r t l => (off r t l 0 (.inl rfl) i s).commute⟩ fun x k => ((word j x k).1.2 0 (.inl rfl) i s).commute) (L.exact _ (L.base_copy _ m))
  · let r : 𝓣 := ⟨t, m⟩
    have few : ∑ t : Set.Ici r, gap 𝒰 (image y (w r t) (Φ r r)) (Φ t r) ≤ 𝓣.card * δ := by
      grw [Finset.sum_le_card_nsmul _ _ δ fun (t : Set.Ici r) _ => h.defect r m t t.1.2 r m (.inl rfl) _ (sec r t t.2), nsmul_eq_mul, Finset.card_univ, set_fintype_card_le_univ, Fintype.card_coe]
    refine le_trans (le_of_tendsto_of_tendsto' (tendsto_gap ..) (tendsto_finsetSum _ fun _ _ => tendsto_gap ..) fun i => ?_) few
    have up := L.base_mono i (show 0 ≤ τ + 1 by positivity) ((L.const 1).2 i)
    refine le_trans (Gauge.anti_right _ (Y' := U₀ r i) (le_inf (fun v u => ?_) fun v u => by simpa only [map_one, add_comm t] using! L.exact t up u.1.2)) ?_
    · simpa only [Pi.one_apply, map_one] using! into (mono j.zero_le one) (sub_self t).ge (gen (r := r) ⟨L.base_mono i (sub_self t).ge ((L.const 1).2 i), by simp⟩ u)
    exact (Gauge.self_inf ..).trans_le ((Gauge.iInf_le_sum ..).trans (Finset.sum_le_sum fun t _ => (Gauge.mono_left _ inf_le_left).trans (Gauge.map_left ..).ge))
  · lift t to 𝓣 using m
    refine (gap_mono inf_le_left le_rfl).trans ((sum (e := δ / ((1 + S.card) ^ J : ℕ)) (f := δ) fun r => ?_).trans
      (by grw [Finset.card_le_card (mono (Finset.mem_range_le early)), card J, ENNReal.mul_div_le]))
    by_cases l : r ≤ t; swap; · exact ⟨Φ t t, by simp, fun _ m => (l (Subtype.coe_le_coe.1 (sub_nonneg.1 (L.nonneg m)))).elim⟩
    refine ⟨image y (w r t) (Φ r t) ⊔ Φ t t, (gap_sup_le ..).trans (by simpa using h.defect r r.2 t t.2 t t.2 (.inr rfl) _ (sec r t l)), fun c k f =>
      le_trans (gap_mono (fun i => map_mono (span fun s o v u => ?_)) le_rfl) ((good r t l).2 c k _ f)⟩
    have b (a : 𝓣) (e) := h.base a a.2 r r.2 t t.2 (.inr e) i _ o.1
    exact ⟨b r (.inl rfl) u.1.1, Set.mem_of_eq_of_mem (s := Φ t t i) congr($((o.2 r t l).map (y i)) v) (b t (.inr rfl) ((mem_iInf _).1 u.2 ⟨t, l⟩))⟩
  refine le_trans (gap_inf (Y := Y j (c.1 + p.1, p.2)) ..) ?_
  rw [show gap 𝒰 (image y (ev <| c.2 ·) _) (Γ _) = 0 from ?_, add_zero]
  swap
  · exact le_zero_iff.1 ((gap_triangle _ (image y (ev <| c.2 ·) (Γ (p.1 + p.2 + 2⁻¹))) _).trans (add_nonpos ((gap_le_gap fun _ => Gauge.map_le ..).trans
      ((gap_mono inf_le_left le_rfl).trans (inside j p _ (by simp)).le)) (L.keeps (L.copy _ (mem c m)) (by dsimp; linarith)).le))
  refine le_trans (b := gap 𝒰 (Y (j + 1) (c.1 + p.1, p.2)) (Y j (c.1 + p.1, p.2))) (gap_le_gap fun i => ?_) ?_
  · let z : {q : 𝓣 × 𝓣 // q.1 ≤ q.2} ⊕ W j → F := Sum.elim (fun q => w q.1.1 q.1.2 i) (·.1.2 i)
    have apart (k) (l : k = 0 ∨ n + j < k) : z ⫫ zone k (c.2 i) := pi_apart.2 (Sum.rec (fun q => off _ _ q.2 k (by lia) i _) fun x => (word j x x.2).1.2 k l i _)
    obtain ⟨g, e⟩ := exists_zone (c.2 i) (n + j + 1)
    obtain ⟨g, fix, moves⟩ := (apart (n + j + 1) (by simp)).exists_glue (g := 1) (h := g) (by rw [one_smul, e]; exact apart 0 (.inl rfl))
    obtain ⟨x, all⟩ := Set.countable_iff_exists_subset_range.1 ((Set.countable_range z).insert (zone (n + j + 1) (c.2 i)))
    obtain ⟨u, a, b, conj⟩ := L.swap i g x
    replace conj (s : F) (m : s ∈ insert (zone (n + j + 1) (c.2 i)) (Set.range z)) : u * s = g • s * u := (all m).elim fun _ e => e ▸ conj _
    have comm (q) : Commute (z q) u := ((conj _ (.inr ⟨q, rfl⟩)).trans congr($(fix.trans (one_smul ..)) q * u.1)).symm
    refine le_trans (Gauge.mono _ ?_ (map_le_iff_le_comap.2 (by simpa using step (c.1 + p.1) p.2 ⟨a, fun r t l => comm (.inl ⟨(r, t), l⟩)⟩ fun x k => comm (.inr ⟨x, k⟩))))
      (Gauge.map_le _ (y i u) ..)
    rintro _ ⟨v, o, rfl⟩
    have := step p.1 p.2 ⟨b, fun r t l => (comm (.inl ⟨(r, t), l⟩)).units_inv_right⟩ (fun x k => (comm (.inr ⟨x, k⟩)).units_inv_right) o.1
    refine ⟨_, out (K := (Y (j + 1) (c.1 + p.1, p.2) i).comap (y i (zone (n + j + 1) (c.2 i)))) (fun r x o e v u => ?_) this, ?_⟩
    · simpa using into ((word j x o).2 c m) ((add_le_add_right e _).trans_eq (add_sub_assoc ..).symm) u
    simp only [← Module.End.mul_apply, ← map_mul, ← mul_assoc, conj _ (.inl rfl), moves, e, Units.mul_inv_cancel_right]
  exact (Finset.single_le_sum_of_canonicallyOrdered (f := fun p => gap 𝒰 (Y (j + 1) p) (Y j p)) (show (c.1 + p.1, p.2) ∈ T from Finset.mem_image₂.2 ⟨c, m, p, k, rfl⟩)).trans flat.le

variable {L} in
theorem IsGrid.exists_net {𝓣 Φ} (h : L.IsGrid 𝓣 δ Φ) (pos : δ ≠ 0) {τ : ℝ} (z : 0 ≤ τ) : ∃ (κ : Type) (l : Filter κ) (Z : κ → _), l.NeBot ∧
    (∀ k, L.Follows 𝓣 δ Φ τ (Z k)) ∧ ∀ ⦃t a⦄ b, ∀ c ∈ L.sec t, t + a ≤ τ →
      Tendsto (fun p : κ × ι => Gauged.gauge ((Z p.1 (a, b) p.2).map (y p.2 (ev (c p.2)))) (Z p.1 (t + a, b) p.2)) (l.curry 𝒰) (𝓝 0) := by
  classical
  choose Z follows small using fun k : Finset (ℝ × (ι → F)) × Finset (ℝ × ℝ) × ℕ =>
    h.exists_follows (ε := (k.2.2 : ℝ≥0∞)⁻¹) pos z {c ∈ k.1 | c.2 ∈ L.sec c.1} (by simp) k.2.1 (by simp)
  refine ⟨_, atTop, Z, inferInstance, follows, fun t a b c m l => ENNReal.tendsto_nhds_zero.2 fun ε p => ?_⟩
  obtain ⟨N, less⟩ := ENNReal.exists_inv_nat_lt p.ne'
  exact (eventually_ge_atTop ({(t, c)}, {(a, b)}, N)).mono fun k o => (tendsto_gap ..).eventually_le_const <|
    (small k (t, c) (Finset.mem_filter.2 ⟨o.1 (by simp), m⟩) (a, b) (o.2.1 (by simp)) l).trans_lt (less.trans_le' (ENNReal.inv_le_inv.2 (Nat.cast_le.2 o.2.2)))

end Letters

end FormsAsCovers.Summit.Robustness.Compare
