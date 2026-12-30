import Gln.Reciprocity.FontaineMazur.Extension.Metric.FramePairs

noncomputable section

open MeasureTheory Set MetricLattice

namespace FontaineMazurTheory.Naming

open IndexRelabelling

theorem sides_ne (m n : ℕ) : sides even even m ≠ sides odd odd n := by
  obtain ⟨m, rfl | rfl⟩ := m.even_or_odd' <;> obtain ⟨n, rfl | rfl⟩ := n.even_or_odd' <;> simp <;> omega

abbrev interchange : ℕ ↪ ℕ := join _ _ sides_ne

theorem even_interchange : (sides even even).trans interchange = even := ext_even_odd (by simp) (by simp)

theorem odd_interchange : (sides odd odd).trans interchange = odd := ext_even_odd (by simp) (by simp)

variable {Λ : DepthSpace} {G : Ground Λ} {μ : Measure ℝ} {D : Grading G.Sub μ} {ι : Type} {close : Set (ι × ℝ)}
  {nets : Set (Finset ι × ℝ)} {V : G.Sub} {s : Splitting G.toBundle} {a b a' b' w : ℕ ↪ ℕ}

variable (G) in
abbrev cross : Tensor G.toBundle G.toBundle G.toBundle := G.tensorOn _ _ sides_ne

theorem cross_lat (Y Z) : (cross G).lat (G.tensor.lat Y G.o) (G.tensor.lat Z G.o) = G.tensor.lat (G.tensor.lat Y Z) G.o := by
  change (G.rename interchange).lat (G.tensor.lat _ _) = _
  simp only [G.lat_unit, ← G.rename_sides_lat, G.rename_rename_lat, even_interchange]

theorem val_cross (V W X) : val ((cross G).left V ⊓ (cross G).right W ⊓ (G.rename odd).sub X) =
    val (G.tensor.left V ⊓ G.tensor.right W ⊓ (G.rename (sides odd odd)).sub X) := by
  conv_rhs => rw [← (G.rename interchange).val_sub, map_inf, map_inf, G.rename_rename_sub, odd_interchange]
  rfl

theorem splits_rename (w) (h : (s.map (G.rename a)).Splits ((G.rename b).sub V)) (ha : a.trans w = a') (hb : b.trans w = b') :
    (s.map (G.rename a')).Splits ((G.rename b').sub V) := by
  simpa only [map_sup, map_inf, Splitting.Splits, Splitting.map_fst, Splitting.map_snd, G.rename_rename_sub, ha, hb] using
    (G.rename w).sub_le_sub.2 h

@[simps!] def event (hD : G.IsDistance D) (f g : ℕ ↪ ℕ) {A : Set ℝ} (hA : MeasurableSet A) : Splitting G.toBundle :=
  .ofDegGE ((between D f g).isCompl hA) (degGE_between hD f g hA) (degGE_between hD f g hA.compl)

theorem splitsLat_map_rename_odd (s : Splitting G.toBundle) (Y) : (s.map (G.rename odd)).SplitsLat (G.tensor.lat Y G.o) :=
  Splitting.splitsLat_left _ G.tensor s (by rw [G.right_eq]; rfl) (by rw [G.right_eq]; rfl) Y

theorem wide_odd (σ : G.Symmetry) (S) : σ.wide.sub ((G.rename odd).sub S) = (G.rename odd).sub S := by
  simpa only [G.right_eq] using σ.wide_right S

namespace Pair

variable (P : Pair D close nets)

@[simps] def push : Pair D close nets where
  p k := (P.p k).trans odd
  apart _ _ ne := (P.apart ne).map odd
  s := P.s.map (G.rename (sides odd odd))
  commutes k w hw A hA := by
    have e : ((P.p k).trans w).trans (sides odd odd) = ((P.p k).trans odd).trans w := by
      obtain rfl | rfl := hw <;> ext <;> simp
    simpa only [map_sup, map_inf, Splitting.Splits, Splitting.map_fst, Splitting.map_snd, rename_sides_frameSplitting, rename_sides_odd, e] using
      (G.rename (sides (.refl ℕ) (sides odd odd))).sub_le_sub.2 (P.commutes k w hw hA)
  le_between x hx := ((G.rename _).sub_le_sub.2 (P.le_between x hx)).trans_eq (rename_between_eq D ((apart_even_trans_odd _).left _) _)
  le_sup x hx := by
    have e (k) : ((P.p k).trans even).trans (sides odd odd) = ((P.p k).trans odd).trans even := by ext; simp
    simpa only [map_finset_sup, Function.comp_def, Splitting.map_fst, rename_sides_frameSplitting, rename_sides_odd, e] using
      (G.rename (sides (.refl ℕ) (sides odd odd))).sub_le_sub.2 (P.le_sup x hx)

structure Linear (V : G.Sub) : Prop where
  left : P.s.Splits ((G.rename even).sub V)
  right : P.s.Splits ((G.rename odd).sub V)
  splits : ∀ k, (probe D (P.p k)).Splits ((G.rename odd).sub V)

variable {P}

theorem Linear.cross_left (h : P.push.Linear V) : (P.s.map (G.rename odd)).Splits ((cross G).left V) := by
  rw [G.tensorOn_left]; exact splits_rename interchange h.left odd_interchange (by simp)

theorem Linear.cross_right (h : P.push.Linear V) : (P.s.map (G.rename odd)).Splits ((cross G).right V) := by
  rw [G.tensorOn_right]; exact splits_rename interchange h.right odd_interchange (by simp)

theorem Linear.splits_both (h : P.Linear V) (k) (hw : w ∈ ({even, odd} : Set (ℕ ↪ ℕ))) :
    (probe D ((P.p k).trans w)).Splits (G.tensor.right (G.tensor.left V)) ∧
      (probe D ((P.p k).trans w)).Splits (G.tensor.right (G.tensor.right V)) := by
  have other {w u} (a : Apart w u) : (probe D ((P.p k).trans w)).Splits ((G.rename odd).sub ((G.rename u).sub V)) := by
    rw [G.rename_rename_sub]; exact splits_of_apart D (apart_even_trans_odd _) (apart_even_trans_odd _) ((a.left _).map _) V
  rw [G.left_eq, G.right_eq]
  obtain rfl | rfl := hw
  exacts [⟨frameSplitting_trans_splits D (h.splits k) _, other apart_even_odd⟩, ⟨other apart_even_odd.symm, frameSplitting_trans_splits D (h.splits k) _⟩]

variable (P)

structure IsLinear (L : Substructure G.toBundle) : Prop where
  left_mem : ∀ S, G.tensor.left S ∈ L.subs
  lat_mem : ∀ Y, G.tensor.lat Y G.o ∈ L.lats
  right_mem : ∀ {V}, (G.rename odd).sub V ∈ L.subs ↔ P.Linear V
  linear : ∀ {V}, V ∈ L.subs → P.push.Linear V
  symmetrySubMemSubspaces : ∀ (σ : G.Symmetry) k {A}, MeasurableSet A → σ.wide.sub (probe D (P.p k) A) ∈ L.subs

theorem exists_isLinear (hD : G.IsDistance D) : ∃ L, P.IsLinear L := by
  let T : Set (Splitting G.toBundle × (ℕ ↪ ℕ)) := {x | (x.1 = P.s ∧ x.2 ∈ ({even, odd} : Set (ℕ ↪ ℕ))) ∨
    ∃ k A, ∃ hA : MeasurableSet A, x.1 = event hD even ((P.p k).trans odd) hA ∧ x.2 = odd}
  let L := Substructure.all fun x : T => (x.1.1.map (G.rename odd)).substructure.comap (G.rename (sides (.refl ℕ) x.1.2))
  have mem {V} : V ∈ L.subs ↔ ∀ s w, (s, w) ∈ T → (s.map (G.rename odd)).Splits ((G.rename (sides (.refl ℕ) w)).sub V) :=
    ⟨fun h _ _ m => h ⟨_, m⟩, fun h x => h _ _ x.2⟩
  have m₁ : (P.s, even) ∈ T := .inl ⟨rfl, .inl rfl⟩
  have m₂ : (P.s, odd) ∈ T := .inl ⟨rfl, .inr rfl⟩
  have m₃ (k) {A} (hA : MeasurableSet A) : (event hD even ((P.p k).trans odd) hA, odd) ∈ T := .inr ⟨k, A, hA, rfl, rfl⟩
  refine ⟨L, fun S => mem.2 fun s w _ => ?_, fun Y x => ?_, ?_, fun {V} h => ?_, fun σ k A hA => mem.2 fun s w m => ?_⟩
  · rw [G.rename_sides_left]
    exact Splitting.splits_left _ G.tensor s (by rw [G.right_eq]; rfl) (by rw [G.right_eq]; rfl) _
  · simpa using splitsLat_map_rename_odd x.1.1 Y
  · intro V
    simp only [mem, rename_sides_odd, Splitting.splits_map]
    refine ⟨fun h => ⟨h _ _ m₁, h _ _ m₂, fun k _ hA => h _ _ (m₃ k hA)⟩, ?_⟩
    rintro h s w (⟨rfl, rfl | rfl⟩ | ⟨k, A, hA, rfl, rfl⟩)
    exacts [h.left, h.right, h.splits k hA]
  · rw [mem] at h
    refine ⟨splits_rename ((sides even (.refl ℕ)).trans interchange) (h _ _ m₁) (by ext; simp) (ext_even_odd (by simp) (by simp)),
      splits_rename ((sides odd (.refl ℕ)).trans interchange) (h _ _ m₂) (by ext; simp) (ext_even_odd (by simp) (by simp)),
      fun k A hA => ?_⟩
    have ne (m n) : even.trans odd m ≠ sides (.refl ℕ) odd n := by
      obtain ⟨n, rfl | rfl⟩ := n.even_or_odd' <;> simp <;> omega
    have := splits_rename (b' := odd) (join _ _ ne) (h _ _ (m₃ k hA)) (odd_trans_join ..) (ext_even_odd (by simp) (by simp))
    rw [push_p, ← rename_sides_frameSplitting, ← rename_sides_frameSplitting]
    exact this
  · suffices h : (s.map (G.rename odd)).Splits (probe D ((P.p k).trans w) A) by
      simpa only [map_sup, map_inf, Splitting.Splits, Splitting.map_fst, Splitting.map_snd, wide_odd, ← σ.wide_rename,
        rename_sides_frameSplitting] using σ.wide.sub_le_sub.2 h
    obtain ⟨rfl, hw⟩ | ⟨l, B, hB, rfl, rfl⟩ := m
    · exact P.commutes k w hw hA
    simp only [Splitting.Splits, Splitting.map_fst, Splitting.map_snd, event_fst, event_snd, rename_between D (apart_even_trans_odd _)]
    exact commute_of_pairwise hD (pairwise_widen (pairwise_widen P.pairwise)) (mem_widen (.inl rfl))
      (mem_widen (mem_widen ⟨l, rfl⟩)) (.inl rfl) (mem_widen (mem_widen ⟨k, rfl⟩)) ((apart_even_trans_odd _).map _) (apart_even_trans_odd _) hA hB

end Pair

end FontaineMazurTheory.Naming
