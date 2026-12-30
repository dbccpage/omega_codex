import Gln.GaussianModel.MaassForms.HardSubspace.OrthogonalCopies.NearestFlag
import Gln.GaussianModel.MaassForms.HardSubspace.OrthogonalCopies.MeshGrading

noncomputable section
namespace Maass.HardSubspace₂.Copies
open GaussianFoundations GaussianFoundations.Flag Lin.Sub
variable {L : Lin} {ι κ α β : Type}

variable (ι) in
def inside (f : Mat α β) : Mat (ι × α) (ι × β) := .of (fun x p => f.app (fun a => x (p.1, a)) p.2) fun _ _ _ => f.app_natural ..

@[simp] theorem inside_app (f : Mat α β) (x : ι × α → L.M) : (inside ι f).app x = fun p => f.app (fun a => x (p.1, a)) p.2 := by simp [inside]

theorem app_mem (f : Mat ι κ) {X : L.Sub α} {x : ι → α → L.M} (h : ∀ i, x i ∈ X) (k) : (fun a => f.app (x · a) k) ∈ X := by
  convert (f.app (fun i => (⟨x i, h i⟩ : X)) k).2 with a
  exact f.app_natural ((Pi.evalAddMonoidHom _ a).comp (AddSubgroupClass.subtype X)) (fun i => ⟨x i, h i⟩) k

variable [Finite ι] [Finite α] [Finite β] [Ranked L]

def relabel (e : α ≃ β) : Map (L.Sub α) (L.Sub β) := .ofRk (reindex e) (fun _ _ => comap_mono _) (comap_top _) (rk_reindex e)

@[simp] theorem relabel_apply (e : α ≃ β) (X : L.Sub α) : relabel e X = X.reindex e := rfl

theorem isEmb_relabel (e : α ≃ β) : (relabel (L := L) e).IsEmb := ⟨⟨rk_reindex e⟩, comap_inf _⟩

theorem repeats_inf (X Y : L.Sub α) : repeats ι (X ⊓ Y) = repeats ι X ⊓ repeats ι Y := by ext; simp [forall_and]

variable [Nonempty ι]

theorem scales_repeats : (repeats ι : Map (L.Sub α) _).Scales (Nat.card ι) := ⟨mod_cast Nat.card_pos, rk_right⟩

theorem repeats_sup (X Y : L.Sub α) : repeats ι (X ⊔ Y) = repeats ι X ⊔ repeats ι Y := scales_repeats.sup (repeats_inf ..)

theorem d2_repeats (y z : GaussianFoundations.Flag (L.Sub α)) : d2 (y.map (repeats ι)) (z.map (repeats ι)) ^ 2 = Nat.card ι * d2 y z ^ 2 :=
  scales_repeats.d2_sq_eq fun _ _ => repeats_inf ..

def diagonal : Map (L.Sub (ι × α)) (L.Sub α) :=
  ⟨comap (.pull Prod.snd), fun _ _ => comap_mono _, by ext; simp [funext_iff], comap_top _, 1, fun X Y l => by
    rw [one_mul, ← excess_of_ge₂ l, ← excess_of_ge₂ (by gcongr)]; exact excess_comap_le₄ ..⟩

@[simp] theorem mem_diagonal {X : L.Sub (ι × α)} {x} : x ∈ diagonal X ↔ (fun p => x p.2) ∈ X := mem_comap.trans (by simp)

@[simp] theorem diagonal_right (X : L.Sub α) : diagonal (X.right ι) = X := by ext; simp

def Repeated (X : L.Sub (ι × α)) : Prop := ∃ Y, repeats ι Y = X

theorem repeated_iff {X : L.Sub (ι × α)} : Repeated X ↔ repeats ι (diagonal X) = X := ⟨by rintro ⟨Y, rfl⟩; simp, fun h => ⟨_, h⟩⟩

theorem repeated_of_kept {X : L.Sub (ι × α)} (h : ∀ f, X ≤ X.comap (Subquot.mat α f)) : Repeated X := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨diagonal X, le_antisymm (fun x m => ?_) fun x m => by simpa using fun i => h (.pull fun _ => i) m⟩
  have k i : (fun p => if p.1 = i then x (i, p.2) else 0) ∈ X := by
    have := h (.extend fun _ => i) (mem_diagonal.1 (mem_right.1 m i))
    simpa [Function.extend_def, eq_comm] using this
  convert sum_mem (t := .univ) fun i _ => k i; ext; simp

variable [Complete L] (a : GaussianFoundations.Flag (L.Sub (ι × α)))

theorem exists_average : ∃ A : GaussianFoundations.Flag _, Nearest Repeated a (A.map (repeats ι)) := by
  obtain ⟨A, h⟩ := exists_nearest (P := Repeated) ⟨⟨_, Map.bot _⟩, ⟨_, Map.top _⟩, by rintro _ _ ⟨X, rfl⟩ ⟨Y, rfl⟩; exact ⟨_, repeats_inf ..⟩,
    by rintro _ _ ⟨X, rfl⟩ ⟨Y, rfl⟩; exact ⟨_, repeats_sup ..⟩⟩ (by simp only [repeated_iff]; exact isClosed_eq (by fun_prop) continuous_id) a
  exact ⟨A.map diagonal, by convert h; ext1 t; exact repeated_iff.1 (h.mem t)⟩

def average : GaussianFoundations.Flag (L.Sub α) := (exists_average a).choose

theorem nearest_average : Nearest Repeated a ((average a).map (repeats ι)) := (exists_average a).choose_spec

theorem d2_average (F : GaussianFoundations.Flag (L.Sub α)) :
    d2 a ((average a).map (repeats ι)) ^ 2 + Nat.card ι * d2 (average a) F ^ 2 ≤ d2 a (F.map (repeats ι)) ^ 2 :=
  d2_repeats (ι := ι) (average a) F ▸ (nearest_average a).le fun _ => ⟨_, rfl⟩

@[simp] theorem average_repeats (F : GaussianFoundations.Flag (L.Sub α)) : average (F.map (repeats ι)) = F := by
  have := d2_average (F.map (repeats ι)) F
  simpa [d2_repeats, d2_comm F, mul_nonpos_iff_pos_imp_nonpos, Nat.card_pos] using this

variable {a}

theorem Lowers.average {f : Mat α β} {l b} (h : Lowers (inside ι f) l a b) : Lowers f l (average a) (average b) := fun t x m => by
  have := (nearest_average a).lowers (nearest_average b) h ?_ t (x := fun p => x p.2) (by simpa)
  · simpa using this
  rintro _ _ ⟨X, rfl⟩ ⟨Z, rfl⟩
  refine ⟨⟨X ⊓ Z.comap f, by ext; simp [forall_and]⟩, X.map f ⊔ Z, ?_⟩
  rw [repeats_sup]; congr 1; ext y; simp only [repeats_apply, mem_right, mem_map]
  refine ⟨fun k => ?_, by rintro ⟨x, k, rfl⟩ i; exact ⟨_, k i, by simp⟩⟩
  choose x k e using k
  exact ⟨fun p => x p.1 p.2, k, by simp [e]⟩

theorem average_mem {P : Class L} (c : P.Closed) (h : ∀ t, P (a t)) (t) : P (average a t) := by
  obtain ⟨B, k⟩ := exists_nearest (isLat_class P) (c _) ((average a).map (repeats ι))
  have := (nearest_average a).le (F := B) fun t => repeated_of_kept fun f => by
    simpa using k.lowers k (f := Subquot.mat α f) (l := 0) (fun t x m => by simpa using app_mem f (mem_right.1 m)) (fun _ _ _ _ => ⟨by in_class, by in_class⟩) t
  obtain rfl : (average a).map (repeats ι) = B := by
    rw [← d2_eq_zero, ← sq_nonpos_iff]; have l := k.le h; simp only [d2_comm _ a] at l; linarith
  rw [← diagonal_right (ι := ι) (average a t)]; exact P.comap (k.mem t)

end Maass.HardSubspace₂.Copies
