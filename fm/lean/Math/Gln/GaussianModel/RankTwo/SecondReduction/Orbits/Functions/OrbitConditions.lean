import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Functions.Defs
import Gln.GaussianModel.RankTwo.Planes.Polynomials.Jets

noncomputable section
namespace RankTwoForms.Integers.Orbits
open GaussianFoundations GaussianFoundations.Galois Maass Planes Leaf Lin.Sub Filter Topology Finset

variable {τ : Scale} {F : Lin} [Tensor F] {𝒜 : Polys τ F} {𝔸 α : Type} [Zero 𝔸] {ι κ : Type} [Finite ι] [Finite κ]

namespace Cover

theorem excess_finsetInf_le_sum_pairs (s : Finset α) (X Y : α → F.Sub ι) : exc (s.inf X) (s.inf Y) ≤ ∑ a ∈ s, exc (X a) (Y a) := by
  induction s using cons_induction with
  | empty => simp
  | cons a s _ h => rw [inf_cons, inf_cons, sum_cons]; exact (excess_inf_inf ..).trans (by gcongr)

theorem excess_finsetInf_right_le_sum (s : Finset α) (X : F.Sub ι) (Y : α → F.Sub ι) : exc X (s.inf Y) ≤ ∑ a ∈ s, exc X (Y a) :=
  (excess_mono₃ (Finset.le_inf fun _ _ => le_rfl) le_rfl).trans (excess_finsetInf_le_sum_pairs s (fun _ => X) Y)

theorem corank_eq (X : F.Sub ι) : exc ⊤ X = Nat.card ι - rk X := by rw [excess_of_ge₂ le_top, rk_top]

theorem corank_inf {s : Finset α} {V X : α → F.Sub ι} (h : exc ⊤ (s.inf V) = ∑ a ∈ s, exc ⊤ (V a)) (l : ∀ a ∈ s, V a ≤ X a) :
    exc ⊤ (s.inf X) = ∑ a ∈ s, exc ⊤ (X a) := by
  refine (excess_finsetInf_right_le_sum ..).antisymm ?_
  have e : ∑ a ∈ s, exc (X a) (V a) + ∑ a ∈ s, exc ⊤ (X a) = ∑ a ∈ s, exc ⊤ (V a) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun a m => by rw [excess_of_ge₂ (l a m), corank_eq, corank_eq]; ring
  linarith [excess_finsetInf_le_sum_pairs s X V, excess_triangle₄ ⊤ (s.inf X) (s.inf V)]

theorem corank_mul {V : F.Sub κ} {X : F.Sub ι} (h : Indep V X) : exc ⊤ (V.left ι ⊔ X.right κ) = exc ⊤ V * exc ⊤ X := by
  simp only [corank_eq, rk_left_sup_right h, Nat.card_prod]; push_cast; ring

theorem sup_inf_of_corank {V X Y : F.Sub ι} (h : exc ⊤ (V ⊔ X ⊓ Y) + exc ⊤ (V ⊔ (X ⊔ Y)) = exc ⊤ (V ⊔ X) + exc ⊤ (V ⊔ Y)) :
    V ⊔ X ⊓ Y = (V ⊔ X) ⊓ (V ⊔ Y) := by
  refine eq_of_le_of_rk_le sup_inf_le ?_
  have := rk_sup_add_inf (V ⊔ X) (V ⊔ Y)
  rw [← sup_sup_distrib_left] at this; simp only [corank_eq] at h; linarith

theorem corank_modular (X Y : F.Sub ι) : exc ⊤ (X ⊓ Y) + exc ⊤ (X ⊔ Y) = exc ⊤ X + exc ⊤ Y := by
  simp only [corank_eq]; linarith [rk_sup_add_inf X Y]

def avg (d : ℕ) (f : Adele → ℝ) : ℝ := (∑ r ∈ range d, f (Angle.node d r)) / d

section
variable {d : ℕ} {f g : Adele → ℝ} {c : ℝ}

theorem avg_add : avg d (fun θ => f θ + g θ) = avg d f + avg d g := by simp [avg, sum_add_distrib, add_div]
theorem avg_sub : avg d (fun θ => f θ - g θ) = avg d f - avg d g := by simp [avg, sub_div]
theorem avg_const (p : 0 < d) : avg d (fun _ => c) = c := by simp [avg, p.ne']

theorem norm_cell {θ} (m : θ ∈ Adele.cell 1) : ‖θ‖ ≤ Adele.cellSize := by simpa using Adele.norm_le_of_mem_cell le_rfl m

theorem avg_mono (h : ∀ θ ∈ Adele.cell 1, f θ ≤ g θ) : avg d f ≤ avg d g := by
  unfold avg; gcongr with r m; exact h _ (Angle.node_mem d r)

theorem avg_le (p : 0 < d) (h : ∀ θ ∈ Adele.cell 1, f θ ≤ c) : avg d f ≤ c := (avg_mono h).trans (avg_const p).le

end

variable (Z : Cover 𝒜 𝔸) {v d r : ℕ} {a : 𝔸} {m : ℝ}

theorem corank_arc (l : r < d) (p : 0 ≤ m) (f : m ≤ v) : exc ⊤ (Z.arc v a d r m) = m / d := by
  simpa using Z.excessInfHermite (v := v) (d := d) {(a, r)} (fun _ => m) (by simpa) (fun _ => p)
    (by simpa using (div_le_self p (mod_cast (by omega : 1 ≤ d))).trans f)

theorem corank_cells (s : Finset (𝔸 × ℕ)) (m : 𝔸 → ℝ) (X : 𝔸 × ℕ → F.Sub (Fin v × ι)) (l : ∀ x ∈ s, x.2 < d) (p : ∀ a, 0 ≤ m a) (f : ∀ a, m a ≤ v)
    (h : ∑ x ∈ s, m x.1 / d ≤ v) : exc ⊤ (s.inf fun x => (Z.arc v x.1 d x.2 (m x.1)).left ι ⊔ X x) = ∑ x ∈ s, exc ⊤ ((Z.arc v x.1 d x.2 (m x.1)).left ι ⊔ X x) := by
  refine corank_inf (s := s) (V := fun x : 𝔸 × ℕ => (Z.arc v x.1 d x.2 (m x.1)).left ι) ?_ fun _ _ => le_sup_left
  simp only [← left_finsetInf, ← left_top (ι := Fin v) (κ := ι), excess_left₂, ← mul_sum]
  rw [Z.excessInfHermite s m l p h, sum_congr rfl fun x n => Z.corank_arc (l x n) (p _) (f _)]

def glue (v : ℕ) (a : 𝔸) (d : ℕ) (m : ℝ) (X : Adele → F.Sub (Fin v × ι)) : F.Sub (Fin v × ι) := (range d).inf fun r => (Z.arc v a d r m).left ι ⊔ X (Angle.node d r)

abbrev cond (v : ℕ) (a : 𝔸) (d : ℕ) (m : ℝ) (X : Adele → F.Sub ι) : F.Sub (Fin v × ι) := Z.glue v a d m fun θ => (X θ).right (Fin v)

section
variable {X Y : Adele → F.Sub (Fin v × ι)}

@[gcongr] theorem glue_mono (h : ∀ θ, X θ ≤ Y θ) : Z.glue v a d m X ≤ Z.glue v a d m Y := inf_mono_fun fun _ _ => sup_le_sup_left (h _) _

theorem glue_le (l : r < d) : Z.glue v a d m X ≤ (Z.arc v a d r m).left ι ⊔ X (Angle.node d r) := Finset.inf_le (mem_range.2 l)

theorem le_glue {Γ} (h : ∀ θ, Γ ≤ X θ) : Γ ≤ Z.glue v a d m X := Finset.le_inf fun _ _ => le_sup_of_le_right (h _)

theorem corank_glue (z : 0 < d) (p : 0 ≤ m) (f : m ≤ v) : exc ⊤ (Z.glue v a d m X) = ∑ r ∈ range d, exc ⊤ ((Z.arc v a d r m).left ι ⊔ X (Angle.node d r)) := by
  simpa [glue, Function.comp_def] using Z.corank_cells (d := d) ((range d).map ⟨Prod.mk a, Prod.mk_right_injective a⟩) (fun _ => m) (fun x => X (Angle.node d x.2))
    (by simp) (fun _ => p) (fun _ => f) (by simpa [mul_div_cancel₀, z.ne'])

theorem map_glue_le (f : Mat ι κ) : (Z.glue v a d m X).map (f.right _) ≤ Z.glue v a d m fun θ => (X θ).map (f.right _) :=
  Finset.le_inf fun _ n => (Lin.Sub.map_mono _ (Finset.inf_le n)).trans (by rw [Lin.Sub.map_sup]; exact sup_le_sup_right (map_le_iff.2 (left_le_comap ..)) _)

theorem excess_glue_le_sub (z : 0 < d) (p : 0 ≤ m) (f : m ≤ v) : exc (Z.glue v a d m X) (Z.glue v a d m Y) ≤
    exc ⊤ (Z.glue v a d m Y) - exc ⊤ (Z.glue v a d m fun θ => X θ ⊔ Y θ) := by
  refine (excess_mono₃ (Z.glue_mono fun θ => le_sup_left (b := Y θ)) le_rfl).trans ?_
  rw [excess_of_ge₂ (Z.glue_mono fun _ => le_sup_right), corank_eq, corank_eq]; linarith

end

section
variable {X Y : Adele → F.Sub ι}

theorem indep_arc {X : F.Sub ι} (o : On 𝒜.sitesᶜ X) : Indep (Z.arc v a d r m) X := On.indep_compl (Z.on_arc ..) o

theorem corank_cond (o : ∀ θ, On 𝒜.sitesᶜ (X θ)) (z : 0 < d) (p : 0 ≤ m) (f : m ≤ v) : exc ⊤ (Z.cond v a d m X) = m * avg d fun θ => exc ⊤ (X θ) := by
  rw [Z.corank_glue z p f, avg, sum_div, mul_sum]
  exact sum_congr rfl fun r n => by rw [corank_mul (Z.indep_arc (o _)), Z.corank_arc (mem_range.1 n) p f]; ring

theorem cond_inf (o : ∀ θ, On 𝒜.sitesᶜ (X θ)) (o' : ∀ θ, On 𝒜.sitesᶜ (Y θ)) : (Z.cond v a d m fun θ => X θ ⊓ Y θ) = Z.cond v a d m X ⊓ Z.cond v a d m Y := by
  refine (inf_congr rfl fun r _ => ?_).trans Finset.inf_inf
  dsimp only
  rw [right_inf]; refine sup_inf_of_corank ?_
  rw [← right_inf, ← right_sup, corank_mul (Z.indep_arc (Class.inf _ (o _) (o' _))), corank_mul (Z.indep_arc (Class.sup _ (o _) (o' _))),
    corank_mul (Z.indep_arc (o _)), corank_mul (Z.indep_arc (o' _)), ← mul_add, corank_modular, mul_add]

theorem excess_cond_le_mul_avg (o : ∀ θ, On 𝒜.sitesᶜ (X θ)) (o' : ∀ θ, On 𝒜.sitesᶜ (Y θ)) (z : 0 < d) (p : 0 ≤ m) (f : m ≤ v) :
    exc (Z.cond v a d m X) (Z.cond v a d m Y) ≤ m * avg d fun θ => exc (X θ) (Y θ) := by
  refine (Z.excess_glue_le_sub z p f).trans_eq ?_
  rw [Z.corank_cond o' z p f, Z.corank_glue z p f]; simp only [← right_sup]
  rw [← Z.corank_glue (X := fun θ => (X θ ⊔ Y θ).right _) z p f, Z.corank_cond (fun θ => Class.sup _ (o θ) (o' θ)) z p f, ← mul_sub, ← avg_sub]
  congr 2; ext θ; simp only [corank_eq]; rw [exc]; ring

theorem cond_sup (o : ∀ θ, On 𝒜.sitesᶜ (X θ)) (o' : ∀ θ, On 𝒜.sitesᶜ (Y θ)) (z : 0 < d) (p : 0 ≤ m) (f : m ≤ v) :
    (Z.cond v a d m fun θ => X θ ⊔ Y θ) = Z.cond v a d m X ⊔ Z.cond v a d m Y := by
  refine (eq_of_le_of_rk_le (sup_le (Z.glue_mono fun _ => right_mono le_sup_left) (Z.glue_mono fun _ => right_mono le_sup_right)) ?_).symm
  have h : exc ⊤ (Z.cond v a d m fun θ => X θ ⊓ Y θ) + exc ⊤ (Z.cond v a d m fun θ => X θ ⊔ Y θ) = exc ⊤ (Z.cond v a d m X) + exc ⊤ (Z.cond v a d m Y) := by
    rw [Z.corank_cond o z p f, Z.corank_cond o' z p f, Z.corank_cond (fun θ => Class.sup _ (o θ) (o' θ)) z p f,
      Z.corank_cond (fun θ => Class.inf _ (o θ) (o' θ)) z p f]
    simp only [← mul_add, ← avg_add, corank_modular]
  rw [Z.cond_inf o o', ← corank_modular (Z.cond v a d m X), add_right_inj, corank_eq, corank_eq] at h; linarith

end

end Cover

namespace Pure
variable {R : Set (F.Map κ κ)} {X Y : F.Sub (κ × ι)} {μ : Type} [Finite μ]

omit [Tensor F]

theorem left_comm {κ' : Type} [Finite κ'] (T : F.Map κ κ') (f : Mat ι μ) (x) : T.left μ ((f.right κ).app x) = (f.right κ').app (T.left ι x) := by
  ext ⟨k, j⟩
  have e : (fun l => f.app (fun i => x (l, i)) j) = f.app (fun i l => x (l, i)) j := funext fun l => f.app_natural (Pi.evalAddMonoidHom _ l) (fun i l => x (l, i)) j
  simp only [Lin.Map.left_apply, Mat.right_app, e]
  exact (f.app_natural ((Pi.evalAddMonoidHom _ k).comp (AddMonoidHomClass.toAddMonoidHom T)) (fun i l => x (l, i)) j).symm

theorem inf (h : Pure R X) (k : Pure R Y) : Pure R (X ⊓ Y) := fun T t x m => ⟨h T t x m.1, k T t x m.2⟩

theorem sup (h : Pure R X) (k : Pure R Y) : Pure R (X ⊔ Y) := fun T t x m => by
  obtain ⟨a, p, b, q, rfl⟩ := Lin.Sub.mem_sup.1 m
  exact Lin.Sub.mem_sup.2 ⟨_, h T t a p, _, k T t b q, (map_add ..).symm⟩

theorem map (h : Pure R X) (f : Mat ι μ) : Pure R (X.map (f.right κ)) := by
  rintro T t _ ⟨x, m, rfl⟩; exact ⟨_, h T t x m, (left_comm ..).symm⟩

theorem comap (h : Pure R X) (f : Mat μ ι) : Pure R (X.comap (f.right κ)) := fun T t x m => by
  rw [Lin.Sub.mem_comap, ← left_comm]; exact h T t _ m

end Pure

theorem left_mem_right {κ' : Type} [Finite κ'] {T : F.Map κ κ'} {X : F.Sub ι} (i : Indep T.graph X) {x} (m : x ∈ X.right κ) : T.left ι x ∈ X.right κ' := by
  have : x ∈ (T.graph.tens X).map (Mat.fst.left ι) := by rw [← map_tens i]; simpa using m
  obtain ⟨y, h, rfl⟩ := this
  have h := mem_tens.1 h
  refine mem_right.2 fun k => ?_
  convert h.2 (.inr k) using 2 with j
  simpa using congrFun (Lin.Map.mem_graph.1 (h.1 j)) k

namespace Cover
variable (Z : Cover 𝒜 𝔸) {v d r : ℕ} {X Y : Adele → F.Sub (Fin v × ι)}

theorem pure_right {X : F.Sub ι} (o : On 𝒜.sitesᶜ X) : Pure (Z.ring v) (X.right (Fin v)) := fun _ t _ => left_mem_right (On.indep_compl (Z.on_ring t) o)

theorem kernel_self (𝒜 : Polys τ F) (v : ℕ) (α) : 𝒜.kernel (Fin v) v α v = ⊥ := by
  rw [← rk_eq_zero, 𝒜.rk_kernel (by simp) v.cast_nonneg le_rfl (by simp), sub_self]

theorem split_top {X : F.Sub (Fin v × ι)} (p : Pure (Z.ring v) X) (l : r < d) : exc ⊤ ((Z.arc v 0 d r v).left ι ⊔ X) = exc ⊤ X / d := by
  simp [Z.split p l v.cast_nonneg le_rfl, kernel_self]

theorem corank_marked (p : ∀ θ, Pure (Z.ring v) (X θ)) (z : 0 < d) : exc ⊤ (Z.glue v 0 d v X) = avg d fun θ => exc ⊤ (X θ) := by
  rw [Z.corank_glue z v.cast_nonneg le_rfl, avg, sum_div]; exact sum_congr rfl fun r n => Z.split_top (p _) (mem_range.1 n)

theorem rk_marked (p : ∀ θ, Pure (Z.ring v) (X θ)) (z : 0 < d) : rk (Z.glue v 0 d v X) = avg d fun θ => rk (X θ) := by
  simpa only [corank_eq, avg_sub, avg_const z, sub_right_inj] using Z.corank_marked p z

theorem marked_inf (p : ∀ θ, Pure (Z.ring v) (X θ)) (q : ∀ θ, Pure (Z.ring v) (Y θ)) :
    (Z.glue v 0 d v fun θ => X θ ⊓ Y θ) = Z.glue v 0 d v X ⊓ Z.glue v 0 d v Y := by
  refine (inf_congr rfl fun r n => sup_inf_of_corank ?_).trans Finset.inf_inf
  have l := mem_range.1 n
  rw [Z.split_top ((p _).inf (q _)) l, Z.split_top ((p _).sup (q _)) l, Z.split_top (p _) l, Z.split_top (q _) l, ← add_div, corank_modular, add_div]

end Cover
end RankTwoForms.Integers.Orbits
