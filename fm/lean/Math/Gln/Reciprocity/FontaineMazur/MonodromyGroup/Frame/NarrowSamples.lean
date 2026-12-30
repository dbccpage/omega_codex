import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Frame.BranchProjections
import Gln.Reciprocity.FontaineMazur.LinearSystem.LocalPermutations

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

namespace Frame

open CatZeroCone EuclideanCone CompleteMetricLattice
open scoped RealInnerProductSpace NNReal

open IndexRelabelling

variable {Λ : DepthSpace} {G : Ground Λ} {s e : ℕ}

theorem both_even (f g : ℕ ↪ ℕ) (n : ℕ) : Move.both f g (2 * n) = 2 * f n := DFunLike.congr_fun (Move.even_trans_both f g) n

theorem both_odd (f g : ℕ ↪ ℕ) (n : ℕ) : Move.both f g (2 * n + 1) = 2 * g n + 1 := DFunLike.congr_fun (Move.odd_trans_both f g) n

theorem rename_place {f g : ℕ ↪ ℕ} (left : ∀ n, g (factor (.inl s : ℕ ⊕ ℕ) n) = f (2 * n))
    (right : ∀ n, g (factor (.inr e : ℕ ⊕ ℕ) n) = f (2 * n + 1)) (V : G.Sub) :
    (G.rename g).sub ((place G s e).sub V) = (G.rename f).sub V := by
  simp only [place, Ground.copy₂, Ground.rename_rename_sub]
  refine congrArg (fun f => (G.rename f).sub V) (ext_parity (fun n => ?_) fun n => ?_) <;> simp [left, right]

@[simp] theorem place_right (V : G.Sub) : (place G s e).sub (G.tensor.right V) = (G.copy (.inr e : ℕ ⊕ ℕ)).sub V := G.copy₂_right _ V

theorem exists_isolate (G : Ground Λ) (o : ℕ) : ∃ k : Embedding G.toBundle G.toBundle,
    (∀ e V, k.sub ((place G o e).sub V) = (G.rename (Move.both (.refl ℕ) (factor (.inr e : ℕ ⊕ ℕ)))).sub V) ∧
    ∀ s ≠ o, ∀ e V, k.sub ((place G s e).sub V) = G.tensor.right ((place G s e).sub V) := by
  obtain ⟨k, inside, outside⟩ := exists_glue (factor (.inl o : ℕ ⊕ ℕ)).injective IndexRelabelling.even.injective IndexRelabelling.odd fun _ _ => by simp; omega
  refine ⟨G.rename k, fun e => rename_place (fun n => by simp [inside, both_even, both_odd]) fun n => ?_, fun s ne e V => ?_⟩
  · rw [outside _ (by simp)]; simp [both_even, both_odd]
  · rw [G.right_eq]
    refine (on_place (u := {.inl o}ᶜ) (by simpa using ne) (by simp) V).rename_congr fun n hn => outside n ?_
    rintro ⟨m, rfl⟩; simp at hn

def narrow (V : G.Sub) : G.Sub := (G.rename (Move.both IndexRelabelling.even (.refl ℕ))).sub V

theorem exists_rename_eq_narrow (G : Ground Λ) (f : ℕ ↪ ℕ) : ∃ g, ∀ V : G.Sub, (G.rename g).sub ((G.rename f).sub V) = narrow V := by
  obtain ⟨g, hg, -⟩ := exists_glue f.injective (Move.both IndexRelabelling.even (.refl ℕ)).injective (IndexRelabelling.odd.trans IndexRelabelling.even) fun n _ => by
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n <;> simp [both_even, both_odd] <;> omega
  exact ⟨g, fun V => by rw [G.rename_rename_sub, narrow, show f.trans g = _ from Function.Embedding.ext hg]⟩

theorem exists_mean_eq (b : Bool) (V : G.Sub) : ∃ z, ∀ s s' (ne : s ≠ s'), (onSamples G ne).filt z = mean b s s' (narrow V) := by
  obtain ⟨f, hf, -⟩ := exists_glue (IndexRelabelling.join (factor (.inl 0 : ℕ ⊕ ℕ)) (factor (.inl 1 : ℕ ⊕ ℕ)) (by simp)).injective
    (Move.both IndexRelabelling.even IndexRelabelling.even).injective (IndexRelabelling.odd.trans IndexRelabelling.even) fun n _ => by
      obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n <;> simp [both_even, both_odd] <;> omega
  have f₀ n : f (factor (.inl 0 : ℕ ⊕ ℕ) n) = 2 * (2 * n) := by simpa [both_even, both_odd] using hf (2 * n)
  have f₁ n : f (factor (.inl 1 : ℕ ⊕ ℕ) n) = 2 * (2 * n) + 1 := by simpa [both_even, both_odd] using hf (2 * n + 1)
  refine ⟨(G.rename f).filt (mean b 0 1 V), fun s s' ne => ?_⟩
  obtain ⟨g, hg, -⟩ := exists_glue (α := (Bool ⊕ ℕ) × ℕ) (a := fun x => factor (x.1.map (cond · 1 0) id : ℕ ⊕ ℕ) x.2)
    (b := fun x => factor (x.1.map (cond · s' s) id) (cond x.1.isLeft (2 * x.2) x.2))
    (by rintro ⟨(_ | _) | _, _⟩ ⟨(_ | _) | _, _⟩ <;> simp) (by rintro ⟨(_ | _) | _, _⟩ ⟨(_ | _) | _, _⟩ <;> simp [ne, ne.symm])
    (spare (ℕ ⊕ ℕ) false) fun _ _ => factor_ne_spare
  have g₀ n : g (factor (.inl 0 : ℕ ⊕ ℕ) n) = factor (.inl s : ℕ ⊕ ℕ) (2 * n) := hg (.inl false, n)
  have g₁ n : g (factor (.inl 1 : ℕ ⊕ ℕ) n) = factor (.inl s' : ℕ ⊕ ℕ) (2 * n) := hg (.inl true, n)
  have g₂ e n : g (factor (.inr e : ℕ ⊕ ℕ) n) = factor (.inr e : ℕ ⊕ ℕ) n := hg (.inr e, n)
  have move {r r' : ℕ} (h : ∀ n, g (factor (.inl r : ℕ ⊕ ℕ) n) = factor (.inl r' : ℕ ⊕ ℕ) (2 * n)) e :
      (G.rename g).sub ((place G r e).sub V) = (place G r' e).sub (narrow V) :=
    (rename_place (fun n => by simp [h, both_even, both_odd]) (fun n => by simp [g₂, both_even, both_odd]) V).trans
      (G.rename_rename_sub (Move.both IndexRelabelling.even (.refl ℕ)) (IndexRelabelling.join (factor (.inl r' : ℕ ⊕ ℕ)) (factor (.inr e : ℕ ⊕ ℕ)) (by simp)) V).symm
  trans (G.rename g).filt (mean b 0 1 V)
  · ext t
    simp only [Embedding.step_filt, onSamples, Ground.copy₂, Ground.rename_rename_sub]
    refine (G.filtOn_proj (Sum.inl '' {0, 1} : Set (ℕ ⊕ ℕ)) _ t).rename_congr ?_
    rintro _ ⟨_, ⟨i, rfl | rfl, rfl⟩, n, rfl⟩ <;> simp [f₀, f₁, g₀, g₁]
  · refine tendsto_nhds_unique (((G.rename g).continuous_filt.tendsto _).comp (tendsto_mean b 0 1 V Function.injective_id))
      ((tendsto_mean b s s' (narrow V) Function.injective_id).congr fun n => ?_)
    simp only [Function.comp, map_runningMean (G.rename g).isConeEmbedding_filt, Embedding.filt_indicator]
    cases b <;> simp only [pair, cond, SupHomClass.map_sup, InfHomClass.map_inf, move g₀, move g₁]

end Frame

end FontaineMazurTheory.Monodromy
