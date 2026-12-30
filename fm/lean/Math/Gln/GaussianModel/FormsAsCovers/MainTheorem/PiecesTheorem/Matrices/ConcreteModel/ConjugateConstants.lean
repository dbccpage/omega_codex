import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.SitePlacement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Product.WeakModule

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda.Host
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Model Model.Over
open Grand.Limit (Divisors)

local notation "I" => ℕ × ℕ × ℕ

variable {F P : Type} [OpField F] {B : Ground} {A : B.Tame tripleUltrafilter} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] [Serves Y.C F]
  {S : Exchange Y.C F} {T : NearSectionPair H S} (h : Host A S.toTwin) (p : Placing B T) {M : Y.Mod H} {L : Flat fun _ => M} {n : Deg H → ℕ} {o : Deg H}

theorem _root_.FormsAsCovers.Summit.Prime.Yoneda.Sites.Row.lies_mat {N : Sites T A} {a b : Deg H} {k l s} (R : N.Row L (a + o) k) (Q : N.Row L (b + o) l) (h : Joins a b s) (i j) :
    Lies (T.reserved ∪ .range T.free) (R.mat Q s i j) := by
  have f := h.isFree T o
  have k (i j) : Lies (T.reserved ∪ .range T.free) (NearSectionPair.sec R.1 Q.1 (QuaternionForms.move T.free s) i j) := by
    obtain ⟨U, sub, count, on⟩ := (lies_move T.free (Nominal.lies s)).exists_countable
    obtain ⟨J, far⟩ := exists_avoid (count.preimage T.free.injective)
    refine (lies_of_const (K := Up Y.C) (Z := T.reserved ∪ U) (J := J.trans T.free) ((T.off_free.mono_left (Set.range_comp_subset_range J T.free)).union_right
      (Set.disjoint_left.2 (Set.forall_mem_range.2 fun t => far.notMem_of_mem_left (a := J t) ⟨t, rfl⟩))) fun c off => ?_).mono (Set.union_subset_union_right _ (sub.trans Set.image_univ.le))
    have res := off.mono (Set.compl_subset_compl.2 Set.subset_union_left)
    obtain ⟨t, free, val⟩ := NearSectionPair.exists_const (T := T) res
    have k := (NearSectionPair.sec_mul R.1 Q.1 Q.1 f (free _) ((free _).mul f) rfl).trans (NearSectionPair.sec_mul R.1 R.1 Q.1 (free _) f ((free _).mul f) (by
      rw [RingHom.map_mul, RingHom.map_mul, val]
      exact commute_off (K := Y.flat.C) (off.mono (Set.compl_subset_compl.2 Set.subset_union_right)) (on.of fun g e => by rw [← seq_smul, e]))).symm
    rw [NearSectionPair.sec_const _ (free _) val, NearSectionPair.sec_const _ (free _) val, Matrix.smul_mul, show emb (Up Y.C) (Up F) c • R.one = R.one * Matrix.diagonal fun _ => emb (Up Y.C) (Up F) c from
      Matrix.ext fun i j => by rw [Matrix.mul_diagonal]; exact commute_off (K := Up Y.C) res ((emb _ (Up F)).lies_iff.2 (R.lies_P i j)), ← Matrix.mul_assoc, NearSectionPair.sec_eq _ _ f,
      NearSectionPair.one_mat, NearSectionPair.mat_one, ← NearSectionPair.sec_eq] at k
    exact (congrFun₂ k i j).trans (Matrix.mul_diagonal ..)
  have const {c : Up Y.C} (o : Lies T.reserved c) := (emb _ (Up F)).lies_iff.2 (o.mono (Set.subset_union_left (t := .range T.free)))
  simp only [Sites.Row.mat, Matrix.mul_apply]
  exact (lying _ _).sum_mem fun _ _ => mul_mem (sum_mem fun _ _ => mul_mem (const (Q.lies ..).1) (k _ _)) (const (R.lies ..).2.1)

theorem isBased (R : ∀ a : Deg H, Grand.Limit.IsConvex a.1 → (h.sites p).Row L (a + o) (n a)) : (Sites.inner R).IsBased h.j := by
  refine ⟨fun _ => h.consts.ge ⟨_, rfl⟩, fun x => (h.exists_κ.choose_spec (mk₃ x)).trans (limHom_mk _ x), ⟨_, _, _, h.consts⟩, fun {ι ν} _ _ a b s u joins const => ?_⟩
  let φ := h.ψ.toRingHom.comp (Bunch.of (K := F)).toRingHom
  obtain ⟨c, e⟩ : ∃ c : ν → I → Y.C, ∀ l q, φ (emb _ _ (c l q)) = u l q := by choose c e using fun l q => h.consts.le (const l q).1; exact ⟨c, e⟩
  have off : Lies (bunch ⁻¹' B.rowsᶜ) c := lies_pi.2 fun l => lies_pi.2 fun q =>
    let ⟨_, a, b, k⟩ := ((h.ψ.comp (emb (Bunch Y.C) _)).lies_iff (x := Bunch.of (c l q))).1 ((congrArg (Lies _) (e l q)).mpr (const l q).2)
    (Bunch.lies_of (X := Y.C) b k).mono (Set.preimage_mono a)
  choose z sites val using fun i k l => exists_rep (J := T.free) Set.subset_union_right ((R _ (joins i).1).lies_mat (R _ (joins i).2) (joins i) k l)
  let x (i : Σ i, Fin (n (b i)) × Fin (n (a i))) (q) := QuaternionForms.move p.J (z i.1 i.2.1 i.2.2 q)
  obtain ⟨U, sub, count, on⟩ := (show Lies (bunch ⁻¹' B.rows ∪ .range (p.site.trans head)) x from lies_pi.2 fun i => lies_pi.2 fun q =>
    (lies_move _ ((sites i.1 i.2.1 i.2.2).apply q)).mono (Set.image_subset_iff.2 fun t => Or.imp (p.rest t) fun ⟨s, e⟩ => ⟨s, e ▸ (p.free s).symm⟩)).exists_countable
  obtain ⟨g, fix, lies⟩ := Free.exists_into count off (p.site.trans head)
  replace lies := lies.mono (Set.union_subset (fun _ m => (sub m.1).resolve_left m.2) le_rfl)
  choose y _ same using fun l q => exists_moved (((lies.apply l).apply q).mono Set.image_univ.ge)
  obtain ⟨w, all⟩ := Set.countable_iff_exists_subset_range.1 (Set.countable_range (Function.uncurry c))
  obtain ⟨_, ⟨θ, rfl⟩, far, k⟩ := OpField.swaps g U w count fix
  have mem (c) : φ (emb Y.C F c) ∈ B.consts := h.consts.ge ⟨c, rfl⟩
  refine ⟨.map (((Pi.constRingHom I _).comp (φ.comp (emb Y.C F).toRingHom)).codRestrict (B.seqs I) fun c => B.mem_seqs.2 fun _ => B.le (mem c)).toMonoidHom θ, y,
    fun _ => ⟨mem _, mem _⟩, fun i k l => ?_, fun l => ?_⟩
  · rw [show A.ι _ = UltraPower.mk tripleUltrafilter (φ <| x ⟨i, k, l⟩ ·) from (congrFun₂ (Sites.ι_act R (joins i)) k l).trans ((congrArg (limHom _) (val i k l).symm).trans (limHom_mk ..))]
    exact (Commute.pi fun q => (commute_off (K := Y.C) far ((on.apply ⟨i, k, l⟩).apply q)).map φ).map (UltraPower.mk tripleUltrafilter)
  rw [← map_mul, ← map_mul]
  refine congrArg _ (funext fun q => ?_)
  obtain ⟨n, eq⟩ : ∃ n, w n = c l q := all ⟨(l, q), rfl⟩
  replace k := congrArg (φ <| emb _ F ·) (k n)
  simp only [map_mul, eq, e] at k
  exact k.trans (congrArg (fun c => φ (emb Y.C F c) * _) ((move_trans ..).trans (same l q)).symm)

end FormsAsCovers.Summit.Prime.Yoneda.Host
