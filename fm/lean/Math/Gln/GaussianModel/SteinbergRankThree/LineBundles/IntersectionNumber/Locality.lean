import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionNumber.Colourings
import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.Weights
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.TopIntersection.Main

noncomputable section

namespace SteinbergRankThree.Bundles.Curves.NefGradedModule.IsTop

open Half Lam Set MeasureTheory Function Number

variable {R : Type*} [Ring R] [Length R]

section
variable {M : Weights} {T : NefGradedModule M R} {B : M.Vert →+ MultilinearMap ℤ (fun _ : Fin 6 => M.Λ) ℝ} (h : T.IsTop B) (D D' : M.Λ)

def form : Form M.wt :=
  have swap {δ μ ν} (i j) (e : ∀ k, ν (Equiv.swap i j k) = μ k) : B δ μ = B δ ν := funext e ▸ h.perm ..
  have a δ w x y z : B δ ![w, x, D, y, z, D'] = B δ ![x, w, D, y, z, D'] := swap 0 1 fun k => by fin_cases k <;> rfl
  have b δ w x y z : B δ ![w, x, D, y, z, D'] = B δ ![w, y, D, x, z, D'] := swap 1 3 fun k => by fin_cases k <;> rfl
  have c δ w x y z : B δ ![w, x, D, y, z, D'] = B δ ![w, x, D, z, y, D'] := swap 3 4 fun k => by fin_cases k <;> rfl
  { map := .mk' (fun δ => .mk' (fun w => .mk' (fun x => .mk' (fun y => .mk' (fun z => B δ ![w, x, D, y, z, D'])
      fun _ _ => by iterate 3 rw [c δ w x y, b δ w x, a δ w]
                    exact (B δ).cons_add ..)
      fun _ _ => AddMonoidHom.ext fun z => by
        change B δ _ = B δ _ + B δ _
        iterate 3 rw [b δ w x, a δ w]
        exact (B δ).cons_add ..)
      fun _ _ => by
        ext y z; change B δ _ = B δ _ + B δ _
        iterate 3 rw [a δ w]
        exact (B δ).cons_add ..)
      fun _ _ => by ext; exact (B δ).cons_add ..)
      fun _ _ => by ext; exact congr($(B.map_add ..) _)
    swap₀ δ ε x y z := by
      have := h.exchange δ ε (Fin.cons 0 ![x, D, y, z, D']) 0
      rwa [Fin.update_cons_zero, Fin.update_cons_zero] at this
    swap₁ := a
    swap₂ := b
    swap₃ := c }

@[simp] theorem form_map (δ w x y z) : (h.form D D').map δ w x y z = B δ ![w, x, D, y, z, D'] := rfl

end

variable [Datum] {P Γ H P' Γ' H' I : Type} [Leaf P] [Group Γ] [MulAction Γ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Γ H]
  [Leaf P'] [Group Γ'] [MulAction Γ' P'] [TopologicalSpace H'] [MeasureSpace H'] [MulAction Γ' H'] [LeafAction P' Γ'] [IsLamination P Γ H] [Finite I]
  {F : Fibred P Γ H P' Γ' H' I} {T : NefGradedModule F.weights R}

theorem eq_zero_of_cover {n} {B : _ →+ MultilinearMap ℤ (fun _ : Fin n => F.weights.Λ) ℝ} (h : T.IsTop B) {δ : verticalFunctions P Γ H} {μ : Fin n → LinePencilWeight H F.p I}
    (p : 0 ≤ δ) (S : Set (Fin n)) (s : Fin n → Sect P Γ H) (e : ∀ i ∈ S, (μ i).1 = (s i).line ∧ (μ i).2 = 0)
    (k : ∀ g z, 0 < δ.1 g z → ∃ i ∈ S, (g, z) ∈ (s i).supp) : B δ μ = 0 := by
  choose! x u using fun i m => (s i).exists_isUnitOn I (p := F.p) ((e i m).1 ▸ (μ i).1.2)
  refine h.eq_zero S x p ?_
  convert F.generates (ι := Option S) (x := (·.elim 1 (x ·))) (μ := (·.elim (F.weights.wt δ).1 (μ · |>.1))) (A := (·.elim {x | δ.1 x.1 x.2 = 0} (s · |>.supp)))
    (Option.rec (.one δ.2 p) fun i => by simpa only [← (e i i.2).1, Option.elim] using u i i.2) fun z => ?_
  · rw [Option.range_eq, image_eq_range]; congr 2; funext i; exact congrArg (x i, (μ i).1, ·) (e i i.2).2
  · exact Option.exists.2 ((p z.1 z.2).eq_or_lt'.imp_right fun l => let ⟨i, m, k⟩ := k _ _ l; ⟨⟨i, m⟩, k⟩)

theorem isLocal {B : _ →+ MultilinearMap ℤ (fun _ : Fin 6 => F.weights.Λ) ℝ} (h : T.IsTop B) (D D') {A : Set (H × P)}
    (k : ∀ δ : verticalFunctions P Γ H, 0 ≤ δ → (∀ x ∈ A, δ.1 x.1 x.2 = 0) → B δ = 0) : (h.form D D').IsLocal (.inl (Line.tame H F.p) (I → ℤ)) A :=
  have lift {G : Type} [AddCommGroup G] (f : LinePencilWeight H F.p I →+ G) {ν : Line.tame H F.p} {C} (t : ν.1.TrivialOn F.p C)
      (k : ∀ (s : Sect P Γ H) t, C ⊆ s.supp → f (⟨s.line, t⟩, 0) = 0) : f (ν, 0) = 0 := by
    obtain ⟨s, t, a, b, e, u, v⟩ := t
    rw [← sub_zero (0 : G)]; nth_rw 1 [← k s a u]; rw [← k t b v, ← map_sub]; exact congrArg f (Prod.ext (Subtype.ext (by simp [e])) (by simp))
  { wt _ _ := rfl
    support p e := by ext; exact congr($(k _ p e) _)
    apart {δ} p e := h.eq_zero_of_cover (p 0) {0, 1, 3, 4} (fun i => .one (δ (![1, 2, 0, 3, 4, 0] i)).2 (p _))
      (by rintro _ (rfl | rfl | rfl | rfl) <;> exact ⟨rfl, rfl⟩) fun g z l => by
        have := e g z
        simp only [mem_insert_iff, mem_singleton_iff, exists_eq_or_imp, exists_eq_left, Sect.supp_one]
        simpa [Fin.exists_fin_succ, show (δ 0).1 g z ≠ 0 from l.ne'] using this
    trivial {a b c ν} _ _ p q r t := lift _ t fun s t u => AddMonoidHom.ext fun z =>
      h.eq_zero_of_cover p {0, 1, 3} ![.one b.2 q, .one c.2 r, s, s, s, s] (by rintro _ (rfl | rfl | rfl) <;> exact ⟨rfl, rfl⟩) fun g z l => by
        by_contra! n
        exact n 3 (by simp) (u ⟨l, (q g z).lt_of_ne' fun e => n 0 (by simp) ((Sect.supp_one b.2 q).ge e),
          (r g z).lt_of_ne' fun e => n 1 (by simp) ((Sect.supp_one c.2 r).ge e)⟩)
    trivial₁ p t := lift _ t fun s t u => AddMonoidHom.ext fun x => AddMonoidHom.ext fun y => AddMonoidHom.ext fun z =>
      h.eq_zero_of_cover p {0} (fun _ => s) (by rintro _ rfl; exact ⟨rfl, rfl⟩) fun _ _ l => ⟨0, rfl, u l⟩ }

end SteinbergRankThree.Bundles.Curves.NefGradedModule.IsTop
