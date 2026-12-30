import Gln.Reciprocity.FontaineMazur.Ground.Defs

noncomputable section

open MetricLattice

namespace FontaineMazurTheory

variable {ι : Type*} [Countable ι] {s t : Set ι} {i j : ι}

namespace IndexRelabelling

variable (ι) in
def code : (ι ⊕ Bool) × ℕ ↪ ℕ := (nonempty_embedding_nat _).some

def factor (i : ι) : ℕ ↪ ℕ := ⟨fun n => code ι (.inl i, n), fun _ _ h => by simpa using h⟩

@[simp] theorem factor_inj {m n : ℕ} : factor i m = factor j n ↔ i = j ∧ m = n := 
  (code ι).injective.eq_iff.trans (by simp)

def Fixes (s : Set ι) (f : ℕ ↪ ℕ) : Prop := ∀ i ∈ s, (factor i).trans f = factor i

open Classical in
def keep (s : Set ι) (b : Bool) : ℕ ↪ ℕ where
  toFun n := if ∃ i ∈ s, ∃ m, code ι (.inl i, m) = n then n else code ι (.inr b, n)
  inj' m n e := by
    dsimp only at e
    split_ifs at e with hm hn hn
    · exact e
    · obtain ⟨_, _, _, rfl⟩ := hm; simp at e
    · obtain ⟨_, _, _, rfl⟩ := hn; simp at e
    · simpa using e

theorem fixes_keep (s : Set ι) (b : Bool) : Fixes s (keep s b) := fun i hi => by
  ext n; exact if_pos ⟨i, hi, n, rfl⟩

theorem keep_ne_keep (s : Set ι) (m n : ℕ) : keep s false m ≠ keep sᶜ true n := by
  intro e
  change (keep s false).toFun m = (keep sᶜ true).toFun n at e
  dsimp only [keep] at e
  split_ifs at e with hm hn hn
  · obtain ⟨i, hi, _, rfl⟩ := hm
    obtain ⟨j, hj, _, rfl⟩ := hn
    simp at e
    exact hj (e.1 ▸ hi)
  · obtain ⟨_, _, _, rfl⟩ := hm; simp at e
  · obtain ⟨_, _, _, rfl⟩ := hn; simp at e
  · simp at e

end IndexRelabelling

namespace Ground

variable {Λ : DepthSpace} (G : Ground Λ)

def copy (i : ι) : Embedding G.toBundle G.toBundle := G.rename (IndexRelabelling.factor i)

def copy₂ (h : i ≠ j) : Embedding G.toBundle G.toBundle :=
  G.rename (IndexRelabelling.join (IndexRelabelling.factor i) (IndexRelabelling.factor j) (by simp [h]))

def IsSupportedOnFactors (s : Set ι) (S : G.Sub) : Prop := ∀ f, IndexRelabelling.Fixes s f → (G.rename f).sub S = S

def LatOn (s : Set ι) (Y : G.Lat) : Prop := ∀ f, IndexRelabelling.Fixes s f → (G.rename f).lat Y = Y

def split (s : Set ι) : Tensor G.toBundle G.toBundle G.toBundle := G.tensorOn _ _ (IndexRelabelling.keep_ne_keep s)

@[simp] theorem copy₂_left (h : i ≠ j) (S : G.Sub) :
    (G.copy₂ h).sub (G.tensor.left S) = (G.copy i).sub S := G.tensorOn_left _ _ _ S

@[simp] theorem copy₂_right (h : i ≠ j) (S : G.Sub) :
    (G.copy₂ h).sub (G.tensor.right S) = (G.copy j).sub S := G.tensorOn_right _ _ _ S

theorem on_copy (h : i ∈ s) (S : G.Sub) : G.IsSupportedOnFactors s ((G.copy i).sub S) := fun f hf => by
  rw [copy, rename_rename_sub, hf i h]

theorem latOn_copy (h : i ∈ s) (Y : G.Lat) : G.LatOn s ((G.copy i).lat Y) := fun f hf => by
  rw [copy, rename_rename_lat, hf i h]

variable {G} {S T : G.Sub} {Y : G.Lat}

theorem IsSupportedOnFactors.mono (h : G.IsSupportedOnFactors s S) (le : s ⊆ t) : G.IsSupportedOnFactors t S := fun f hf => h f fun i hi => hf i (le hi)

theorem IsSupportedOnFactors.sup (hS : G.IsSupportedOnFactors s S) (hT : G.IsSupportedOnFactors s T) : G.IsSupportedOnFactors s (S ⊔ T) := fun f hf => by
  rw [map_sup, hS f hf, hT f hf]

theorem IsSupportedOnFactors.inf (hS : G.IsSupportedOnFactors s S) (hT : G.IsSupportedOnFactors s T) : G.IsSupportedOnFactors s (S ⊓ T) := fun f hf => by
  rw [map_inf, hS f hf, hT f hf]

theorem IsSupportedOnFactors.left (h : G.IsSupportedOnFactors s S) : (G.split s).left S = S :=
  (G.tensorOn_left ..).trans (h _ (IndexRelabelling.fixes_keep _ _))

theorem IsSupportedOnFactors.right (h : G.IsSupportedOnFactors sᶜ S) : (G.split s).right S = S :=
  (G.tensorOn_right ..).trans (h _ (IndexRelabelling.fixes_keep _ _))

theorem LatOn.left (h : G.LatOn s Y) : (G.split s).lat Y G.o = Y :=
  (G.tensorOn_lat_o ..).trans (h _ (IndexRelabelling.fixes_keep _ _))

theorem LatOn.right (h : G.LatOn sᶜ Y) : (G.split s).lat G.o Y = Y :=
  (G.tensorOn_o_lat ..).trans (h _ (IndexRelabelling.fixes_keep _ _))

theorem IsSupportedOnFactors.val_inf (hS : G.IsSupportedOnFactors s S) (hT : G.IsSupportedOnFactors sᶜ T) : val (S ⊓ T) = val S * val T := by
  simpa only [hS.left, hT.right] using (G.split s).val_inf S T

end Ground

end FontaineMazurTheory
