import js from "@eslint/js";
import tseslint from "typescript-eslint";

export default tseslint.config(
  js.configs.recommended,
  ...tseslint.configs.recommended,
  {
    files: ["src/domain/**/*.ts"],
    rules: {
      "no-restricted-imports": [
        "error",
        {
          patterns: [
            {
              group: [
                "react*",
                "@supabase/*",
                "echarts*",
                "three*",
                "katex*",
                "d3*",
                "lucide-react",
                "../application/*",
                "../infrastructure/*",
                "../presentation/*",
                "../app/*",
                "../../application/*",
                "../../infrastructure/*",
                "../../presentation/*",
                "../../app/*",
              ],
              message:
                "Clean Architecture violation: src/domain must have zero outward or framework imports.",
            },
          ],
        },
      ],
    },
  },
  {
    files: ["src/application/**/*.ts"],
    rules: {
      "no-restricted-imports": [
        "error",
        {
          patterns: [
            {
              group: [
                "react*",
                "@supabase/*",
                "echarts*",
                "three*",
                "katex*",
                "d3*",
                "../infrastructure/*",
                "../presentation/*",
                "../app/*",
                "../../infrastructure/*",
                "../../presentation/*",
                "../../app/*",
              ],
              message:
                "Clean Architecture violation: src/application may depend only on src/domain.",
            },
          ],
        },
      ],
    },
  },
  {
    files: ["src/presentation/**/*.{ts,tsx}"],
    rules: {
      "no-restricted-imports": [
        "error",
        {
          patterns: [
            {
              group: [
                "@supabase/*",
                "../infrastructure/*",
                "../../infrastructure/*",
                "../../../../infrastructure/*",
              ],
              message:
                "Clean Architecture violation: src/presentation must call application use cases via context, never infrastructure or Supabase directly.",
            },
          ],
        },
      ],
    },
  }
);
