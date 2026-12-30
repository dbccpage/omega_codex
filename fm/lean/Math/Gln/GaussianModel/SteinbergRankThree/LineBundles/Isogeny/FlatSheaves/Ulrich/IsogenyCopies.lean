import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.Ulrich.PolynomialExpansions
noncomputable section
namespace SteinbergRankThree.Isogeny.Layers.Ulrich
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub
variable {L : Lin} {R ι α β : Type} [CommRing R] [Algebra ℂ R] [Fintype α] [Fintype β] [Fintype ι]

theorem rk_opImage_le [Ranked L] (M : Matrix α β (Op L)) (Y : L.Sub β) (h : ∀ v ∈ Y, ∀ a, ∑ b, M a b (v b) = 0) :
    rk (opImage M) ≤ Fintype.card β - rk Y := by
  obtain ⟨Γ, g⟩ : ∃ Γ : L.Sub (β ⊕ α), ∀ v w, Sum.elim v w ∈ Γ ↔ (fun a => ∑ b, M a b (v b)) = w := ⟨_, fun _ _ => rel_matGraph M⟩
  have m (w) : w ∈ Γ.map .snd ↔ ∃ v : β → L.M, ∀ a, ∑ b, M a b (v b) = w a := by rw [mem_map_snd]; simp [Lin.Sub.Rel, g, funext_iff]
  have e : opImage M = Γ.map .snd := Lin.Sub.ext fun w => (Classical.epsilon_spec (p := fun X : L.Sub α => ∀ w, w ∈ X ↔ _) ⟨_, m⟩ w).trans (m w).symm
  have a : rk (Γ.map .fst) = rk Γ := rk_map_eq fun x m e => by
    rw [← Sum.elim_comp_inl_inr x, g] at m; simp [funext_iff] at e m ⊢; simp [← m, e]
  have b : rk (Y.map (.inl : Mat β (β ⊕ α))) = rk Y := rk_map_eq (by simp [funext_iff])
  have c : Y.map .inl ≤ Γ ⊓ ker .snd := map_le_iff.2 fun v m => by simpa [g, funext_iff] using h v m
  rw [e, ← Nat.card_eq_fintype_card]; linarith [rk_exact .snd Γ, rk_mono c, rk_le_card (Γ.map .fst)]

namespace Relations
variable [Scalars L] (Z : Relations L R) {u : Coeffs (Op L)}

structure Describes (Q : Bool → Pt R) (u : Coeffs (Op L)) : Prop where
  η : Z.Expands (Q false) (Q false).η u.η
  η' : Z.Expands (Q false) (Q true).η u.η'
  x (b) : Z.Expands (Q false) ((Q true).x b) (u.x · b)
  y (b) : Z.Expands (Q true) ((Q false).x b) (u.y · b)

variable {Z}

theorem Describes.repPt (P : Bool → ι → Pt R) (j) (h : Z.Describes (P · j) u) : ∀ f, Z.RepPt (P false) j (u.generic j f) (P f j)
  | false => ⟨Expands.rep (c := ![1, 0]) (by simp [Expands]) (by simp; rfl), Expands.rep (c := ![0, 1]) (by simp [Expands]) (by simp; rfl),
    (h.η.rep (by simp [Coeffs.generic, Coeffs.source, Fin.sum_univ_three])).cast (by simp)⟩
  | true => by refine ⟨(h.x 0).rep ?_, (h.x 1).rep ?_, (h.η'.rep ?_).cast (by simp)⟩ <;> simp [Coeffs.generic, Coeffs.target, Fin.sum_univ_three]

variable [DecidableEq ι]

theorem IsFree.mul_eq_one {P : ι → Pt R} (F : Z.IsFree P) {j} {Q : Pt R} {x y : Matrix (Fin 2) (Fin 2) (Op L)}
    (h : ∀ b, Z.Expands (P j) (Q.x b) (x · b)) (k : ∀ b, Z.Expands Q ((P j).x b) (y · b)) : x * y = 1 := by
  have e (Q : Pt R) : ∀ i : Fin 2, Q.x₀ ^ (1 - i.1) * Q.x₁ ^ i.1 = Q.x i := by simp [Pt.x]
  ext a b v
  refine F.eq_single (j := j) (v := ((x * y) · b v)) (w := ((1 : Matrix _ _ (Op L)) · b v)) ?_ a
  simp only [Expands, e] at h k ⊢
  trans (P j).x b • Z.of v
  · simp only [k b, h, Matrix.mul_apply, Op.sum_apply, map_sum, Finset.smul_sum]; exact Finset.sum_comm
  · clear h k; revert b; simp

theorem Describes.isIsogeny {Q : Bool → Pt R} {t : ℂ} (h : Z.Describes Q u) (F : ∀ f, Z.IsFree fun _ : Unit => Q f)
    (l : ∀ f, (Q f).Lies (algebraMap ℂ R (bif f then 0 else t))) : u.IsIsogeny (scalar t) := by
  have r := h.repPt (fun f _ => Q f) ()
  refine ⟨(F false).mul_eq_one (j := ()) h.x h.y, (F true).mul_eq_one (j := ()) h.y h.x, fun f f' a m b n => ?_, (F false).lies (r false) (l false),
    by simpa using (F false).lies (r true) (l true)⟩
  obtain ⟨_, _, a⟩ := (r f).coords m
  obtain ⟨_, _, b⟩ := (r f').coords n
  exact (F false).unique (a.mul b) (b.mul a) (mul_comm ..)

theorem Describes.commute {Q : Bool → Pt R} {t b : Op L} (h : Z.Describes Q u) (i : u.IsIsogeny t)
    (k : ∀ {n r} {c : Fin (n + 1) → Op L}, Z.Expands (Q false) r c → ∀ i, Commute (c i) b) : ∀ a ∈ u.entries, Commute a b := by
  rintro _ (((⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩)
  · exact k h.η a
  · exact k h.η' a
  · exact k (h.x a.2) a.1
  have : Commute u.y (.diagonal fun _ => b) :=
    .units_inv_left (u := ⟨_, _, i.x_mul_y, i.y_mul_x⟩) (Matrix.ext fun a c => by simpa using (k (h.x c) a).eq)
  exact show u.y a.1 a.2 * b = b * u.y a.1 a.2 by simpa using congr($this.eq a.1 a.2)

theorem rep_pencils {P : Bool → ι → Pt R} {u : ι → Coeffs (Op L)} (h : ∀ j, Z.Describes (P · j) (u j)) {m} (p : Fin m → Pencil ι) :
    ∃ a, ∀ r c, Z.Rep (P false) a (pencils (scalar .I) u p r c) (segreTensorMatrix (algebraMap ℂ R .I) P p r c) := by
  refine ⟨∑ j, (2 • .single (p j).a 1 + 2 • .single (p j).b 1), fun r c => Rep.prod fun j => ((h _).repPt P _ _).segre ?_ _ _⟩
  rw [← map_pow, ← map_pow]; exact ((h _).repPt P _ _).turn _

private theorem central (c : ℂ) (x : Op L) : Commute (scalar c) x := by
  refine Op.ext fun v => ((Op.rel_graph (x := x) (v := fun _ => c • v) (w := fun _ => c • x v)).1 ?_).symm
  rw [Lin.Sub.Rel]
  convert Scalars.scalar_mem x.graph c ((Op.rel_graph (x := x) (v := fun _ => v) (w := fun _ => x v)).2 rfl) using 1
  ext (_ | _) <;> rfl

theorem exists_copies [Ranked L] {P : Bool → ι → Pt R} {t : ℂ} (lies : ∀ f j, (P f j).Lies (algebraMap ℂ R (bif f then 0 else t)))
    (F : ∀ f, Z.IsFree (P f))
    (span : ∀ f {f' j n r}, IsCoord (P f' j) n r →
      1 ≤ rk (Z.sub (Sum.elim (fun _ : Unit => r) fun i : Fin (n + 1) => (P f j).x₀ ^ (n - i) * (P f j).x₁ ^ i.1)))
    (segre : ∀ {m} (p : Fin m → Pencil ι) a, Fintype.card ((Fin m → Fin 2) × Finset.Iic a) - rk (inter fun r =>
      Z.sub fun q : _ × Finset.Iic a => segreTensorMatrix (algebraMap ℂ R .I) P p r q.1 * mono (P false) a q.2) ≤ hilbert p a) :
    ∃ u : ι → Coeffs (Op L), AreCopies (scalar t) (scalar .I) u := by
  have (j : ι) : ∃ u, Z.Describes (P · j) u := by
    have (f : Bool) {f' n r} (h : IsCoord (P f' j) n r) : ∃ c : Fin (n + 1) → Op L, Z.Expands (P f j) r c :=
      Z.exists_expansion (eq_bot_iff.2 fun v m => funext ((F f).eq_single (j := j) (w := 0) (by simpa [mem_sub] using m))) (span f h)
    choose c h using this
    have x (f) : ∀ b, IsCoord (P f j) 1 ((P f j).x b) := Fin.forall_fin_two.2 ⟨.x₀, .x₁⟩
    exact ⟨⟨_, _, fun a b => c false (x true b) a, fun a b => c true (x false b) a⟩, h _ .η, h _ .η, fun b => h _ (x true b), fun b => h _ (x false b)⟩
  choose u h using this
  have iso (j) := (h j).isIsogeny (fun f => (F f).single j) (lies · j)
  refine ⟨u, iso, fun j k ne a m b n => ?_, by simp [← map_pow], fun _ _ _ => ⟨central .., central ..⟩, fun p a => ciSup_le fun s => ?_⟩
  · exact (h j).commute (iso j) (fun e i => ((h k).commute (iso k) (fun f i' => (F false).commute ne.symm f e i' i) b n).symm) a m
  refine (rk_opImage_le _ _ fun v m r => ?_).trans (segre p a)
  obtain ⟨_, this⟩ := rep_pencils h p
  exact (F false).coeff (fun q : _ × Finset.Iic a => (this r.1 q.1).mul (.single (Finset.mem_Iic.1 q.2.2))) (mem_inter.1 m r.1) r.2
